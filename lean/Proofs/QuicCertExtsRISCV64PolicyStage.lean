import Expected.QuicCertExtsRISCV64Machine
import Proofs.QuicCertExtsRISCV64Children
import Proofs.QuicCertExtsGrants

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (mappedRead)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.DerNext.RISCV64 (afterPrefix midway offsetWord advance frameAdvance)

variable {a : Invocation} {l : Load .linuxRV} {s : RAMMachine} {i : Nat} {j : Site} {bs : List UInt8}

set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

structure PolicyStaged (a : Invocation) (s : RAMMachine) (bs : List UInt8) : Prop where
  pc : s.regs.get? .PC = some a.b.policyEntry
  stack : s.regs.get? .x2 = some (a.b.childSP .linuxRV)
  link : s.regs.get? .x1 = some (a.b.policyResume .linuxRV)
  frame : PlatformFrame a s
  base : s.regs.get? .x10 = some (a.b.slot .linuxRV 64)
  count : s.regs.get? .x11 = some (a.b.slot .linuxRV 72)
  dest : s.regs.get? .x12 = some (a.b.slot .linuxRV 80)
  extent : (policyGuest a s).count = bs.length
  content : ExtUnderstood.slice (mappedRead a.physical s) (a.b.slot .linuxRV 64) bs.length = bs


theorem oidGrant (g : Geometry .linuxRV a.b) :
    canWrite a.b (a.b.slot .linuxRV 80) 8 := by
  refine ⟨.inr (.inr (.inr rfl)),?_,.inr (g.slotInside (by decide) (by decide)).1⟩
  rw [g.stageOffset (by decide)]
  have := g.facts.alignment
  omega

theorem safeOID (e : Loaded l a) (n : Nat) (hn : n < 8) :
    ¬ protectedOID a (ExtUnderstood.address (a.physical (a.b.slot .linuxRV 80)) n).toNat := by
  have g := e.geometry
  have write := oidGrant (a := a) g
  unfold ExtUnderstood.address
  rw [←e.writeLinear _ _ write n hn]
  rintro (bad | ⟨m,hm,eq⟩)
  · exact e.writesApart _ _ write n hn bad
  have x := congrArg BitVec.toNat (e.writeInjective _ _ _ write n hn (BitVec.eq_of_toNat_eq eq))
  have pos := g.stageOffset (off := 80+n) (by omega)
  rw [Buffers.slot,BitVec.ofNat_add,←BitVec.add_assoc] at pos
  unfold Buffers.slot at x
  rw [pos] at x
  have y := g.stageOffset (off := 64+m) (by omega)
  unfold Buffers.slot at y
  omega

theorem policyEntry (e : Loaded l a) (len : bs.length = 3) (h : PolicyStaged a s bs) :
    Quic.ExtUnderstood.RISCV64.key a.callee.policy (policyGuest a s) = policyKey .linuxRV a.b bs ∧
    Quic.ExtUnderstood.RISCV64.Loaded a.callee.policy (policyGuest a s) := by
  have r := e.link
  have g := e.geometry
  have key : Quic.ExtUnderstood.RISCV64.key a.callee.policy (policyGuest a s) =
      policyKey .linuxRV a.b bs := by
    unfold Quic.ExtUnderstood.RISCV64.key policyKey
    rw [←r.policyEntry,r.policyReturn,h.extent]
    exact congrArg (fun x => policyKey .linuxRV a.b x) h.content
  obtain ⟨misa,sup,cfg,mode,_⟩ := e.live s h.frame
  obtain ⟨st,tm,ms,mprv,tr⟩ := e.translation s h.frame.regs
  have write := oidGrant (a := a) g
  have read (v : Address) (n : Nat) (grant : canRead a.b v n) :
      Quic.ExtUnderstood.RISCV64.ReadGrant (mapping a s) s v n := by
    obtain ⟨ta,rd,unmask,_⟩ := e.reads s h.frame v n grant
    exact ⟨unmask,⟨⟨_,ta,rd⟩⟩⟩
  refine ⟨key,r.policyIdentity,?_,?_,?_,h.stack,h.base,h.count,h.dest,mode,
    ⟨st,ms,mprv⟩,⟨tm,tr⟩,misa,sup,cfg,?_,g.facts.aligned,?_,trivial,?_,?_,?_,?_,
    e.words s h.frame _ write,e.stablePolicy s h.frame (h.extent.trans len),
    e.stablePolicyWrite s h.frame (h.extent.trans len),e.writeLinear _ _ write,safeOID e,?_⟩
  · rw [key]; exact g.policyCall bs len
  · rw [←r.policyEntry]; exact h.pc
  · rw [r.policyReturn]; exact h.link
  · rw [←r.policyEntry]; exact e.aligned (a.b.policy .linuxRV) (by simp [Buffers.images])
  · rw [r.policyReturn]
    have even : a.b.entry.toNat % 4 = 0 := e.aligned _ List.mem_cons_self
    change (a.b.entry + 540).toNat % 2 = 0
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),Nat.add_mod]
    have even' : a.b.entry.toNat % 2 = 0 := by omega
    rw [even']; decide +kernel
  · rw [←r.policyEntry,r.policyReturn]; exact g.policyOutside
  · rw [←r.policyEntry]; exact e.policyFetch s h.frame
  · apply read
    refine ⟨.inr (.inr (.inr rfl)),?_,.inr (.inr
      (g.slotInside (off := 72) (n := 8) (by decide) (by decide)).2)⟩
    change (a.b.slot .linuxRV 72).toNat % 8 = 0
    rw [g.stageOffset (by decide)]
    have := g.facts.alignment
    omega
  · rw [h.extent,len]
    exact fun k hk => read _ _ ⟨.inl rfl,Nat.mod_one _,.inr (.inr (g.oidRead hk))⟩
  · intro v out k hk eq
    apply out
    have same := e.writeInjective _ _ _ write k hk ((e.writeLinear _ _ write k hk).trans eq.symm)
    rw [←same]
    have pos := g.stageOffset (off := 80+k) (by omega)
    rw [Buffers.slot,BitVec.ofNat_add,←BitVec.add_assoc] at pos
    change (ExtUnderstood.region (a.b.slot .linuxRV 80) 8).Contains _
    have base := g.stageOffset (off := 80) (by decide)
    simp only [ExtUnderstood.region,Quic.Baseline.Region.Contains,base]
    unfold Buffers.slot
    rw [pos]
    omega

end Quic.CertExts.RISCV64
