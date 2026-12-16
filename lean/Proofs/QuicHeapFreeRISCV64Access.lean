import Proofs.QuicHeapFreeRISCV64Ops

noncomputable section
namespace Quic.HeapFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

theorem load_state8 {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off src dst d : Nat} (atSite : At (a := a) load s off) (site : off ∈ sites)
    (sr : ReadableReg src) (dw : WritesReg dst) {v : Address} (has : HasWord s src v)
    (imm : BitVec 12) (decoded : expand (instructionAt off) = .LOAD (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), false, 8))
    (adr : v + sign_extend (m := 64) imm = ptr (buffers load.actualEntry a) d)
    (fit : d+8 ≤ a.extent) (aligned : d % 8 = 0) {value : Nat}
    (data : Quic.HeapAlloc.readLE (stateBytes (bytes a s) (buffers load.actualEntry a)) d 8 = value)
    (obs : observe (address load.actualEntry off) off s = readEvent (buffers load.actualEntry a) off
      (ptr (buffers load.actualEntry a) d) 8) :
    let t := regStep load.actualEntry off s dst (BitVec.ofNat 64 value)
    Tracked load.actualEntry [readEvent (buffers load.actualEntry a) off (ptr (buffers load.actualEntry a) d) 8] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  let p := buffers load.actualEntry a
  have l : Leases p imageBytes.length 0 := entry.leases
  have scope := state_read8 l fit aligned
  have eval := one_load8 entry atSite site sr dw v has imm decoded (adr.symm ▸ scope)
  have mapped :
      mappedBytes (mapping a s) (v+sign_extend (m := 64) imm) 8 = BitVec.ofNat 64 value := by
    rw [adr]
    exact word_nat ((state_word l fit (by decide)).trans data)
  dsimp only at eval ⊢
  simpa only [mapped, obs] using eval

theorem load_state4 {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off src dst d : Nat} (atSite : At (a := a) load s off) (site : off ∈ sites)
    (sr : ReadableReg src) (dw : WritesReg dst) {v : Address} (has : HasWord s src v)
    (imm : BitVec 12) (decoded : expand (instructionAt off) = .LOAD (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), true, 4))
    (adr : v + sign_extend (m := 64) imm = ptr (buffers load.actualEntry a) d)
    (fit : d+4 ≤ a.extent) (aligned : d % 4 = 0) {value : Nat}
    (data : Quic.HeapAlloc.readLE (stateBytes (bytes a s) (buffers load.actualEntry a)) d 4 = value)
    (obs : observe (address load.actualEntry off) off s = readEvent (buffers load.actualEntry a) off
      (ptr (buffers load.actualEntry a) d) 4) :
    let t := regStep load.actualEntry off s dst (BitVec.ofNat 64 value)
    Tracked load.actualEntry [readEvent (buffers load.actualEntry a) off (ptr (buffers load.actualEntry a) d) 4] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  let p := buffers load.actualEntry a
  have l : Leases p imageBytes.length 0 := entry.leases
  have scope := state_read4 l fit aligned
  have eval := one_load4 entry atSite site sr dw v has imm decoded (adr.symm ▸ scope)
  have mapped :
      (mappedBytes (mapping a s) (v+sign_extend (m := 64) imm) 4).zeroExtend 64 = BitVec.ofNat 64 value := by
    rw [adr]
    apply word_nat
    change ((mappedBytes (mapping a s) (ptr p d) 4).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth_of_le (by decide : 8*4 ≤ 64)]
    exact (state_word l fit (by decide)).trans data
  dsimp only at eval ⊢
  simpa only [mapped, obs] using eval

theorem store_state8 {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off bas src d value : Nat} (atSite : At (a := a) load s off) (site : off ∈ sites)
    (br : ReadableReg bas) (sr : ReadableReg src) {v : Address} (base : HasWord s bas v)
    (source : HasWord s src (BitVec.ofNat 64 value))
    (imm : BitVec 12) (decoded : expand (instructionAt off) = .STORE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 bas), 8))
    (adr : v + sign_extend (m := 64) imm = ptr (buffers load.actualEntry a) d)
    (fit : d+8 ≤ a.extent) (aligned : d % 8 = 0) (range : value < 2^64)
    (obs : observe (address load.actualEntry off) off s = writeEvent (buffers load.actualEntry a) off
      (ptr (buffers load.actualEntry a) d) 8) :
    let p := buffers load.actualEntry a
    let t := storeStep p.entry off s (a.physical (ptr p d)) 8 (BitVec.ofNat 64 value)
    Tracked p.entry [writeEvent p off (ptr p d) 8] s t ∧ At (a := a) load t (off + instructionWidth off) ∧
      bytes a t = absoluteWrites p [⟨d,8,value⟩] (bytes a s) := by
  let p := buffers load.actualEntry a
  have l : Leases p imageBytes.length 0 := entry.leases
  have scope := state_write8 l fit aligned
  have eval := one_store8 entry atSite site br sr v _ _ base source imm decoded adr scope
    (state_align l fit (by decide) aligned)
  dsimp only at eval ⊢
  have eq : (BitVec.ofNat 64 value).setWidth (8*8) = BitVec.ofNat 64 value := BitVec.setWidth_eq _
  rw [eq, obs] at eval
  exact ⟨eval.1, eval.2, mapped_store entry fit (by decide) (by decide) range scope⟩

theorem store_state4 {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off bas src d value : Nat} (atSite : At (a := a) load s off) (site : off ∈ sites)
    (br : ReadableReg bas) (sr : ReadableReg src) {v : Address} (base : HasWord s bas v)
    (source : HasWord s src (BitVec.ofNat 64 value))
    (imm : BitVec 12) (decoded : expand (instructionAt off) = .STORE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 bas), 4))
    (adr : v + sign_extend (m := 64) imm = ptr (buffers load.actualEntry a) d)
    (fit : d+4 ≤ a.extent) (aligned : d % 4 = 0) (range : value < 2^32)
    (obs : observe (address load.actualEntry off) off s = writeEvent (buffers load.actualEntry a) off
      (ptr (buffers load.actualEntry a) d) 4) :
    let p := buffers load.actualEntry a
    let t := storeStep p.entry off s (a.physical (ptr p d)) 4 (BitVec.ofNat 32 value)
    Tracked p.entry [writeEvent p off (ptr p d) 4] s t ∧ At (a := a) load t (off + instructionWidth off) ∧
      bytes a t = absoluteWrites p [⟨d,4,value⟩] (bytes a s) := by
  let p := buffers load.actualEntry a
  have l : Leases p imageBytes.length 0 := entry.leases
  have scope := state_write4 l fit aligned
  have eval := one_store4 entry atSite site br sr v _ _ base source imm decoded adr scope
    (state_read4 l fit aligned).2.1
  dsimp only at eval ⊢
  have eq : (BitVec.ofNat 64 value).setWidth (8*4) = BitVec.ofNat 32 value := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show value < 2^64 by omega)]
  rw [eq, obs] at eval
  exact ⟨eval.1, eval.2, mapped_store entry fit (by decide) (by decide) range scope⟩

end Quic.HeapFree.RISCV64
