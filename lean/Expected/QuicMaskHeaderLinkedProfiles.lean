import Expected.QuicMaskHeaderARM64
import Expected.QuicMaskHeaderRISCV64
import Expected.QuicMaskHeaderX86_64

namespace Quic.MaskHeader.LinkedProfiles

/-- Preferred linked virtual addresses in the seven development runners in
manifest SHA-256 229ad823000537fdb6ab9fb78c793131e50dc0482525945e2f8523e4c48dae21.
The image assumptions are instantiated after a uniform load slide. -/
def arm64At (address : BitVec 64) : Prop :=
  (∀ (slide : BitVec 64) s, ARM64.Entry (slide + address) s →
    ∃ t, ARM64.Fetched (ARM64.program (slide + address)) s
      (ARM64.fixedTrace (slide + address) s) t ∧
      t.mem = ARM64.outputMemory s ∧ ARM64.NormalReturn s t) ∧ ARM64.PublicTrace

def x86At (address : BitVec 64) : Prop :=
  (∀ (slide : BitVec 64) s r w x, X86_64.Entry (slide + address) s r w x →
    ∃ t, X86_64.Fetched (slide + address) s (X86_64.fixedTrace (slide + address) s) t ∧
      t.mem = X86_64.resultMemory s ∧ X86_64.NormalReturn s t) ∧ X86_64.PublicTrace

open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM in
def riscv64At (address : BitVec 64) : Prop :=
  (∀ (slide : BitVec 64) c, c.base = slide + address → RISCV64.Entry c →
    ∃ t, (RISCV64.run RISCV64.sites.length).run c.initial = .ok (some (RISCV64.fixedTrace c)) t ∧
      t.mem = (patchWord c.initial c.physical (RISCV64.resultWord c)).mem ∧
      RISCV64.NormalReturn c t) ∧ RISCV64.PublicTrace

def LinuxARM64 : Prop := arm64At 0x248770
def MacOSARM64 : Prop := arm64At 0x100009450
def WindowsARM64 : Prop := arm64At 0x140012340
def LinuxX86_64 : Prop := x86At 0x238590
def MacOSX86_64 : Prop := x86At 0x100009c20
def WindowsX86_64 : Prop := x86At 0x140013f10
def LinuxRISCV64 : Prop := riscv64At 0x4e710

def Expected : Prop :=
  LinuxARM64 ∧ MacOSARM64 ∧ WindowsARM64 ∧ LinuxX86_64 ∧ MacOSX86_64 ∧ WindowsX86_64 ∧
  LinuxRISCV64

end Quic.MaskHeader.LinkedProfiles
