//! Thin C-ABI wrapper around ac-kernel.
//! All policy evaluation and JSON parsing runs inside the #![forbid(unsafe_code)]
//! ac-kernel crate; this sibling crate contains only the minimal extern "C"
//! pointer marshaling required by the C ABI.

use std::ffi::{CStr, CString};
use std::os::raw::c_char;

static VERSION_CSTR: &[u8] = b"0.1.0\0";

/// Returns a static NUL-terminated version string. Caller must NOT free it.
#[no_mangle]
pub extern "C" fn ac_kernel_version() -> *const c_char {
    VERSION_CSTR.as_ptr() as *const c_char
}

fn to_c_string(s: String) -> *mut c_char {
    match CString::new(s) {
        Ok(cs) => cs.into_raw(),
        Err(_) => CString::new("{\"ok\":false,\"error\":\"interior NUL in output\"}")
            .unwrap()
            .into_raw(),
    }
}

/// Evaluates a NUL-terminated UTF-8 JSON request (single object or array) across
/// AML-001 .. AML-006. Returns a newly allocated NUL-terminated JSON string that
/// the caller must release with ac_kernel_free_string.
#[no_mangle]
pub unsafe extern "C" fn ac_kernel_eval_json(request_json: *const c_char) -> *mut c_char {
    if request_json.is_null() {
        return to_c_string(ac_kernel::dispatch::format_error_json("null request pointer"));
    }
    let cstr = CStr::from_ptr(request_json);
    match cstr.to_str() {
        Ok(s) => to_c_string(ac_kernel::dispatch::eval_json_str(s)),
        Err(_) => to_c_string(ac_kernel::dispatch::format_error_json("invalid UTF-8 in request")),
    }
}

/// Frees a string returned by ac_kernel_eval_json. Safe to call with NULL.
#[no_mangle]
pub unsafe extern "C" fn ac_kernel_free_string(ptr: *mut c_char) {
    if !ptr.is_null() {
        drop(CString::from_raw(ptr));
    }
}
