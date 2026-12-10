/* Exercise all valid inputs in the actual local helper. */
.text
.globl _start
_start:
    mov x19, #0
    adr x20, input
    adr x21, output
1:
    str x19, [x20]
    mov x9, #-1
    str x9, [x21]
    mov x0, x20
    mov x1, x21
    bl quic_vput2
    cbnz x0, 2f
    lsr x9, x19, #8
    orr w9, w9, #0x40
    ldrb w10, [x21]
    cmp w9, w10
    b.ne 2f
    ldrb w10, [x21, #1]
    and w9, w19, #0xff
    cmp w9, w10
    b.ne 2f
    ldrh w9, [x21, #2]
    mov w10, #0xffff
    cmp w9, w10
    b.ne 2f
    ldr w9, [x21, #4]
    cmn w9, #1
    b.ne 2f
    add x19, x19, #1
    cmp x19, #4, lsl #12
    b.ne 1b
    mov x0, #0
    b 3f
2:  mov x0, #1
3:  mov x8, #93
    svc #0
.data
.p2align 3
input: .zero 8
output: .zero 8
