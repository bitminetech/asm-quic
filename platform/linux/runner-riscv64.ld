/* Keep the registered Linux riscv64 core entry and call addresses stable
   as unwind records change the size of the preceding read-only sections.
   Preserve LLD's section order and let it reject any overlap. */
SECTIONS {
    .text 0x41eb0 : { *(.text .text.*) }
}
INSERT AFTER .eh_frame;
