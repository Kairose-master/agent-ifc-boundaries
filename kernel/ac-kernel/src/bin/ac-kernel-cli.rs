//! Streaming NDJSON / JSON-batch CLI for ac-kernel across AML-001 .. AML-006.
//! Zero external dependencies; inherits memory safety (#![forbid(unsafe_code)]).
#![forbid(unsafe_code)]

use ac_kernel::dispatch::{eval_json_str, format_error_json, KERNEL_VERSION};
use std::io::{self, BufRead, Read, Write};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.iter().any(|a| a == "--version" || a == "-V") {
        println!("ac-kernel-cli {}", KERNEL_VERSION);
        return;
    }
    if args.iter().any(|a| a == "--help" || a == "-h") {
        println!("Usage: ac-kernel-cli [--batch] [--version]");
        println!("Reads NDJSON requests (one JSON object per line) from stdin and writes JSON decisions to stdout.");
        println!("With --batch, reads a single JSON array or object from stdin and writes JSON to stdout.");
        return;
    }

    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());

    if args.iter().any(|a| a == "--batch") {
        let mut buf = String::new();
        if let Err(e) = io::stdin().read_to_string(&mut buf) {
            let _ = writeln!(out, "{}", format_error_json(&format!("stdin read error: {}", e)));
            let _ = out.flush();
            std::process::exit(1);
        }
        let _ = writeln!(out, "{}", eval_json_str(&buf));
        let _ = out.flush();
        return;
    }

    let stdin = io::stdin();
    let mut reader = io::BufReader::new(stdin.lock());
    let mut line = String::new();
    loop {
        line.clear();
        match reader.read_line(&mut line) {
            Ok(0) => break,
            Ok(_) => {
                let trimmed = line.trim();
                if trimmed.is_empty() {
                    continue;
                }
                let resp = eval_json_str(trimmed);
                if writeln!(out, "{}", resp).is_err() {
                    break;
                }
                let _ = out.flush();
            }
            Err(e) => {
                let _ = writeln!(out, "{}", format_error_json(&format!("stdin read error: {}", e)));
                let _ = out.flush();
                std::process::exit(1);
            }
        }
    }
}
