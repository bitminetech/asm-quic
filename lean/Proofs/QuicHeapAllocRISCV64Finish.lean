import Proofs.QuicHeapAllocRISCV64Invariant

noncomputable section
namespace Quic.HeapAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers} {m : Bytes}

theorem clear (e : LoadedEntry l a) (h : Hold l a .empty m s) :
    Goes l a s .clear (.publish 0) m := by
  let p := buffers l.actualEntry a
  obtain ⟨pc,mem,r10,r12⟩ := h
  obtain ⟨s216,run216,pc216,m216,w216_10,w216_12,w216_11⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+216,4,none⟩] s u ∧
        At (a := a) l u 220 ∧ bytes a u = m ∧
        HasWord u 10 (p.state) ∧
        HasWord u 12 (p.payload) ∧
        HasWord u 11 (BitVec.ofNat 64 (0)) := by
    have step216 := one_addi e (off := 216) (src := 0) (dst := 11) pc (by decide) (by decide) (by decide)
      (0) (by rfl) (0) rfl
    have value216 : (0) + sign_extend (m := 64) (0 : BitVec 12) = BitVec.ofNat 64 (0) := by
      rfl
    rw [value216] at step216
    let s216 := regStep l.actualEntry 216 s 11 (BitVec.ofNat 64 (0))
    have run216 := step216.1
    have m216 := (bytes_mem_congr (a := a) (s := s216) (t := s) rfl).trans mem
    have w216_10 : HasWord s216 10 (p.state) :=
      regStep_keeps r10 (by decide) (by decide) (by decide)
    have w216_12 : HasWord s216 12 (p.payload) :=
      regStep_keeps r12 (by decide) (by decide) (by decide)
    have w216_11 : HasWord s216 11 (BitVec.ofNat 64 (0)) :=
      word_set (by decide) _
    exact ⟨s216,run216,step216.2,m216,w216_10,w216_12,w216_11⟩
  exact ⟨s216,run216,pc216,m216,w216_11,w216_10,w216_12⟩

theorem finish (e : LoadedEntry l a) {v : Nat} (h : Hold l a (.publish v) m s) :
    Goes l a s .finish .returned ((Write.mk (buffers l.actualEntry a).payload.toNat 8 v).apply m) := by
  let p := buffers l.actualEntry a
  obtain ⟨pc,mem,r11,r10,r12⟩ := h

  have align : p.payload.toNat % 8 = 0 := e.leases.aligned _ (by simp [p])
  have scope220 : siteWrite p p.payload 8 ∧ p.payload.toNat % 8 = 0 :=
    ⟨⟨Or.inr ⟨rfl,align⟩,Or.inr ⟨Nat.le_refl _,Nat.le_refl _⟩⟩,align⟩
  obtain ⟨s220,run220,pc220,m220,w220_10⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+220,4,some (.write,p.payload,8)⟩] s u ∧
        At (a := a) l u 224 ∧ bytes a u = (Write.mk p.payload.toNat 8 v).apply (m) ∧
        HasWord u 10 (p.state) := by
    have step220 := one_store8 e (off := 220) (base := 12) (src := 11) pc (by decide) (by decide) (by decide)
      (p.payload) (BitVec.ofNat 64 (v)) (p.payload) r12 r11 (0) rfl
      (by exact BitVec.add_zero _) scope220.1 scope220.2
    dsimp only at step220
    let s220 := storeStep l.actualEntry 220 s (a.physical (p.payload)) 8 ((BitVec.ofNat 64 (v)).setWidth (8*8))
    have run220 := step220.1
    have obs220 : observe (address l.actualEntry 220) 220 s =
        ⟨p.entry+220,4,some (.write,p.payload,8)⟩ := by
      have word : s.regs.get? .x12 = some (p.payload) := r12
      simp only [observe,reg,word,Option.getD_some]
      rfl
    rw [obs220] at run220
    have m220 : bytes a s220 = (Write.mk p.payload.toNat 8 v).apply m := by
      have eq := storeWord e (stage l.actualEntry 220 s) _ 8 v (by decide) scope220.1
      have eqm : bytes a (stage l.actualEntry 220 s) = m := (bytes_mem_congr (s := stage l.actualEntry 220 s)
        (t := s) rfl).trans mem
      rw [eqm] at eq
      exact eq
    have w220_10 : HasWord s220 10 (p.state) :=
      store_keeps r10 (by decide) (by decide)
    exact ⟨s220,run220,step220.2,m220,w220_10⟩
  obtain ⟨s224,run224,pc224,m224,w224_10⟩ :
      ∃ u, Steps l.actualEntry [⟨p.entry+224,4,none⟩] s220 u ∧
        At (a := a) l u 228 ∧ bytes a u = (Write.mk p.payload.toNat 8 v).apply (m) ∧
        HasWord u 10 (BitVec.ofNat 64 (0)) := by
    have step224 := one_addi e (off := 224) (src := 0) (dst := 10) pc220 (by decide) (by decide) (by decide)
      (0) (by rfl) (0) rfl
    have value224 : (0) + sign_extend (m := 64) (0 : BitVec 12) = BitVec.ofNat 64 (0) := by
      rfl
    rw [value224] at step224
    let s224 := regStep l.actualEntry 224 s220 10 (BitVec.ofNat 64 (0))
    have run224 := step224.1
    have m224 := (bytes_mem_congr (a := a) (s := s224) (t := s220) rfl).trans m220
    have w224_10 : HasWord s224 10 (BitVec.ofNat 64 (0)) :=
      word_set (by decide) _
    exact ⟨s224,run224,step224.2,m224,w224_10⟩
  have step228 := one_return e (off := 228) pc224 (by decide) rfl
  let s228 := jumpStep l.actualEntry 228 s224 (returnPC l)
  have run228 := step228.1
  have m228 := (bytes_mem_congr (a := a) (s := s228) (t := s224) rfl).trans m224
  have w228_10 : HasWord s228 10 (BitVec.ofNat 64 (0)) :=
    jump_keeps w224_10 (by decide) (by decide)

  exact ⟨s228,steps_append run220 (steps_append run224 run228),step228.2.1,w228_10,step228.2.2,
    ((pc224.known.set _ _).set _ _).set _ _,m228⟩

end Quic.HeapAlloc.RISCV64
