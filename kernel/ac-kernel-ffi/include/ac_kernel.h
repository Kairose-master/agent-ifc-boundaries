#ifndef AC_KERNEL_H
#define AC_KERNEL_H

#ifdef __cplusplus
extern "C" {
#endif

/**
 * Returns the static NUL-terminated ac-kernel version string (e.g. "0.1.0").
 * Caller must NOT free the returned pointer.
 */
const char* ac_kernel_version(void);

/**
 * Evaluates a NUL-terminated UTF-8 JSON request (single object or JSON array)
 * across suites AML-001 through AML-006 and policy presets B0..B3, A1..A5.
 *
 * Returns a heap-allocated NUL-terminated UTF-8 JSON response string.
 * Caller MUST free the returned pointer with ac_kernel_free_string().
 */
char* ac_kernel_eval_json(const char* request_json);

/**
 * Releases a string allocated by ac_kernel_eval_json(). Safe to call with NULL.
 */
void ac_kernel_free_string(char* ptr);

#ifdef __cplusplus
}
#endif

#endif /* AC_KERNEL_H */
