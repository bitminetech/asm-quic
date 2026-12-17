/* Keep the registered Linux x86-64 core entry and call addresses stable
   as libc updates change the size of the preceding read-only sections.
   Preserve LLD's section order and let it reject any overlap. */
SECTIONS {
    .text 0x230c40 : { *(.text .text.*) }
}
INSERT AFTER .eh_frame;
