/* Exercise all valid inputs in the actual local helper. */
.text
.globl _start
_start:
    li s1, 0
    la s2, input
    la s3, output
1:
    sd s1, 0(s2)
    li t0, -1
    sd t0, 0(s3)
    mv a0, s2
    mv a1, s3
    call quic_vput2
    bnez a0, 2f
    srli t0, s1, 8
    ori t0, t0, 0x40
    lbu t1, 0(s3)
    bne t0, t1, 2f
    andi t0, s1, 255
    lbu t1, 1(s3)
    bne t0, t1, 2f
    lhu t0, 2(s3)
    li t1, 65535
    bne t0, t1, 2f
    lw t0, 4(s3)
    li t1, -1
    bne t0, t1, 2f
    addi s1, s1, 1
    li t0, 16384
    bne s1, t0, 1b
    li a0, 0
    j 3f
2:  li a0, 1
3:  li a7, 93
    ecall
.data
.p2align 3
input: .zero 8
output: .zero 8
