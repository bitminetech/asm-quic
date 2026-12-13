import Proofs.QuicDerSigGetX86_64Blocks

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address region)
open Quic.DerIntGet.X86_64
  (atPC reg write cmp logical arithmetic branch store returned compareBelow)
open Quic.Put24.Contract (Load)

def capacitySite (p : Public) : Nat :=
  if p.foundCapacity < 8 ∨ p.signatureCapacity < 64 then 186 else 26

def capacityTrace (p : Public) : List Access :=
  [⟨p.entry, none, none⟩, ⟨address p.entry 4, some (address p.bounds 8, 8), none⟩,
    ⟨address p.entry 9, none, none⟩] ++
  if p.foundCapacity < 8 then [] else
    [⟨address p.entry 15, some (address p.bounds 16, 8), none⟩,
     ⟨address p.entry 20, none, none⟩]

private theorem stackReserve (s : Cpu) (b : Address) :
    (scalar b s 0).regs.rsp = s.regs.rsp - 72 := rfl

theorem capacityPrefix {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g) :
    let p := key (os := os) l g.cpu
    ∃ t, Executes l.actualEntry (integerActual l) (capacityTrace p) g.cpu t ∧
      t.rip = address p.entry (capacitySite p) ∧ t.mem = g.cpu.mem ∧
      t.regs.rsp = g.cpu.regs.rsp - 72 ∧ t.ms = none ∧ Frame g.cpu t ∧
      t.regs.rdi = p.input ∧ t.regs.rsi = p.bounds ∧
      t.regs.rdx = p.found ∧ t.regs.rcx = p.signature := by
  let b := l.actualEntry
  let s := g.cpu
  let p := key (os := os) l s
  let s0 := scalar b s 0
  let s1 := scalar b s0 1
  let s2 := scalar b s1 2
  let s3 := scalar b s2 3
  let s4 := scalar b s3 4
  have route1 : Cc.b.eval s1.flags = decide (p.foundCapacity < 8) := by
    unfold s1 s0 p
    change Cc.b.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsi + 8)) 8 _) = _
    exact compareBelow _ _ _
  have s2Form : s2 = atPC b (if p.foundCapacity < 8 then 186 else 15) s1 := by
    unfold s2 scalar branch
    rw [route1]
    split <;> simp_all
  have s3Form : s3 = atPC b 20 (cmp (atPC b (if p.foundCapacity < 8 then 186 else 15) s1)
      .q (s.mem.readSize .q (s.regs.rsi + 16)) 64) := by
    unfold s3
    rw [s2Form]
    rfl
  have route2 : Cc.b.eval s3.flags = decide (p.signatureCapacity < 64) := by
    rw [s3Form]
    exact compareBelow _ _ _
  have s4Form : s4 = atPC b (if p.signatureCapacity < 64 then 186 else 26) s3 := by
    unfold s4 scalar branch
    rw [route2]
    split <;> simp_all
  have code := codeCanonical h
  have headReady : BlockReady b [0, 1, 2] s := by
    refine ⟨by decide, ?_, h.image, by intro bad; contradiction, ?_⟩
    · exact h.pc.trans (Quic.DerIntGet.address_zero _).symm
    refine ⟨by decide, rfl, h.image, by intro bad; contradiction, ?_⟩
    exact ⟨by decide, rfl, h.image, by intro bad; contradiction, trivial⟩
  have pMem : s2.mem = s.mem := by rw [s2Form]; rfl
  have pStack : s2.regs.rsp = s.regs.rsp - 72 := by
    rw [s2Form]
    exact stackReserve s b
  have firstTrace : blockTrace b [0, 1, 2] s =
      [⟨p.entry, none, none⟩, ⟨address p.entry 4, some (address p.bounds 8, 8), none⟩,
        ⟨address p.entry 9, none, none⟩] := by
    have pc : s.rip = b := h.pc
    simp [blockTrace, inst, table, instructions, offsetsX86_64, scalar, observe,
      Quic.DerIntGet.X86_64.observe, atPC, reg, Ea.addr, Ea.offset, Regs.get, Scale.toVal,
      arithmetic, write, cmp, address, p, key, pc, b, Regs.set]
  obtain ⟨first, firstFrame, firstLive⟩ := blockExec (integer := integerActual l) headReady h.live code.1 code.2
  change Executes b (integerActual l) (blockTrace b [0, 1, 2] s) s s2 at first
  rw [firstTrace] at first
  by_cases short : p.foundCapacity < 8
  · have pc : s2.rip = address p.entry (capacitySite p) := by
      rw [s2Form, capacitySite, if_pos short, if_pos (Or.inl short)]
      rfl
    have run : Executes b (integerActual l) (capacityTrace p) s s2 := by
      simpa only [capacityTrace, if_pos short, List.append_nil] using first
    refine ⟨s2, run, pc, pMem, pStack, firstLive, firstFrame, ?_⟩
    rw [s2Form]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have at3 : s2.rip = address b (offset ⟨3, by decide⟩) := by
      change s2.rip = address b 15
      rw [s2Form, if_neg short]
      rfl
    have tailReady : BlockReady b [3, 4] s2 :=
      ⟨by decide, at3, pMem.symm ▸ h.image, by intro bad; contradiction,
        by decide, rfl, pMem.symm ▸ h.image, by intro bad; contradiction, trivial⟩
    obtain ⟨tail, laterFrame, laterLive⟩ :=
      blockExec (integer := integerActual l) tailReady firstLive code.1 code.2
    change Executes b (integerActual l) (blockTrace b [3,4] s2) s2 s4 at tail
    have tailTrace : blockTrace b [3,4] s2 =
        [⟨address p.entry 15, some (address p.bounds 16, 8), none⟩,
          ⟨address p.entry 20, none, none⟩] := by
      rw [s2Form, if_neg short]
      change [Access.mk (address b 15)
          (some (({base := some .rsi, disp := 16} : Ea).addr (atPC b 15 s1)
            (address (address b 15) 5), 8)) none, ⟨address b 20, none, none⟩] = _
      simp [atPC, Ea.addr, Ea.offset, Regs.get, Regs.set, Scale.toVal,
        arithmetic, write, cmp, p, key, b, address, s1, s0, scalar, reg]
    rw [tailTrace] at tail
    have pc : s4.rip = address p.entry (capacitySite p) := by
      simp only [s4Form, capacitySite, or_iff_right short]
      rfl
    have run : Executes b (integerActual l) (capacityTrace p) s s4 := by
      simpa only [capacityTrace, if_neg short] using append first tail
    refine ⟨s4, run, pc, ?_, ?_, laterLive, firstFrame.trans laterFrame, ?_⟩
    · rw [s4Form, s3Form]
      rfl
    · rw [s4Form, s3Form]
      exact stackReserve s b
    · rw [s4Form, s3Form]
      exact ⟨rfl, rfl, rfl, rfl⟩

end Quic.DerSigGet.X86_64
