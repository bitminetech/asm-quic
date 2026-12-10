/* Check boundary widths and status in the built local helper. */
.text
.globl _start
_start:
    adr x19, cases
    adr x20, input
    adr x21, output
    mov x22, #8
1:  ldr x9, [x19]
    str x9, [x20]
    mov x9, #-1
    str x9, [x21]
    mov x0, x20
    mov x1, x21
    bl quic_vlen
    cbnz x0, 2f
    ldr x9, [x21, #-8]
    movz x10, #0x5678
    movk x10, #0x1234, lsl #16
    cmp x9, x10
    b.ne 2f
    ldr x9, [x21, #8]
    cmp x9, x10
    b.ne 2f
    ldr x9, [x21]
    ldr x10, [x19, #8]
    cmp x9, x10
    b.ne 2f
    ldr x9, [x20]
    ldr x10, [x19]
    cmp x9, x10
    b.ne 2f
    add x19, x19, #16
    subs x22, x22, #1
    b.ne 1b
    mov x0, #0
    b 3f
2:  mov x0, #1
3:  mov x8, #93
    svc #0
.data
.p2align 3
cases:
.quad 0, 1, 63, 1, 64, 2, 16383, 2, 16384, 4, 1073741823, 4, 1073741824, 8, 4611686018427387903, 8
input: .zero 8
before: .quad 0x12345678
output: .zero 8
after: .quad 0x12345678
