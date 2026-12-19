import Proofs.QuicCryptoOutRISCV64Resumed
import Proofs.QuicCryptoOutPayload
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def replyLog (p : Buffers) : List Event :=
  [⟨p.entry + 92, 4, [(.read, frameBase p + 120,8)]⟩,
   ⟨p.entry + 94, 4, []⟩]

theorem replyScope (e : Loaded load a) :
    Scoped .linuxRV a.b (replyLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  refine Scoped.cons (g.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 120,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 120 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 94) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure Reply (a : Invocation) (s : RAMMachine) (pc : Nat) : Prop where
  base : Base a s pc
  held : Held a s
  data : Mirror a.b.extent (view (bytes a s) a.b.state) a.x.acquired
  pointer : HasWord s 5 (BitVec.ofNat 64 a.x.allocation.payload)

theorem extentBound (e : Loaded load a) : a.x.size ≤ 2^64 := by
  have h : a.b.state.toNat + a.b.extent ≤ 2^64 := e.geometry.state
  rw [← e.input.extent];omega

theorem reply (e : Loaded load a) (d : Resumed a s) :
    ∃ z, Runs a (replyLog a.b) s z ∧
      Reply a z (if a.x.allocation.payload = 0 then 190 else 98) := by
  have c := d.held
  have h := d.base
  have p := h.here
  have cell : Cell .linuxRV a.b (a.b.allocRequest .linuxRV + 8) :=
    ⟨Geometry.inStack e.geometry.output.1,e.geometry.output.1,
     subvalid e.geometry.scratch e.geometry.output.1,e.geometry.output.2.2⟩
  obtain ⟨v⟩ := e.input.valid
  have small := Input.allocationBound v (extentBound e)
  have zero : decide (BitVec.ofNat 64 a.x.allocation.payload = 0#64) =
      decide (a.x.allocation.payload = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    try rfl
  rw [e.caller] at p
  have val : mappedBytes (mapping a s) (a.b.allocRequest .linuxRV + 8) 8 = BitVec.ofNat 64 a.x.allocation.payload :=
    (mappedWord (m := bytes a s) cell.fit rfl).trans d.data.1
  obtain ⟨r,q⟩ := one_load8 e p (by decide) (src := 2) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.sp 120 rfl
    (a.b.allocRequest .linuxRV + 8) (outputAddr a.b).symm ⟨by decide,cell.aligned,.inr (.inr (.inr cell.read))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at r q
  let u := regStep load.actualEntry 92 s 5 (BitVec.ofNat 64 a.x.allocation.payload)
  change At (a := a) load u 94 at q
  have word : HasWord u 5 (BitVec.ofNat 64 a.x.allocation.payload) := word_set (validReg _ (by decide)) _
  have branch := one_branch e q (by decide) (lhs := 5) (rhs := 0) (target := 190)
    .eq 96 _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl) word rfl rfl (pc_relative _ _ rfl) rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,zero,decide_eq_true_eq] at branch
  have path := r.append branch.1
  simp only [observe,reg2 h.sp,e.width,List.cons_append,List.nil_append] at path
  have pass : Held a u := ⟨c.bank,c.state.regKeep (by decide),c.msg.regKeep (by decide),c.slot.regKeep (by decide),c.tls.regKeep (by decide),c.count.regKeep (by decide)⟩
  by_cases empty : a.x.allocation.payload = 0
  · simp only [if_pos empty] at path branch ⊢
    let z := jumpStep load.actualEntry 94 u (address load.actualEntry 190)
    have kept : Held a z := ⟨pass.bank,pass.state.jump,pass.msg.jump,pass.slot.jump,pass.tls.jump,pass.count.jump⟩
    refine ⟨z,?_,kept.base ?_ (h.sp.regKeep (by decide)).jump (h.framed.mem branch.2.frame rfl),
      kept,d.data.2,word.jump⟩
    · unfold replyLog;rw [e.entry];exact path
    · rw [e.caller];exact branch.2
  · simp only [if_neg empty] at path branch ⊢
    let z := skipStep load.actualEntry 94 u
    have kept : Held a z := ⟨pass.bank,pass.state.skip,pass.msg.skip,pass.slot.skip,pass.tls.skip,pass.count.skip⟩
    refine ⟨z,?_,kept.base ?_ (h.sp.regKeep (by decide)).skip (h.framed.mem branch.2.frame rfl),
      kept,d.data.2,word.skip⟩
    · unfold replyLog;rw [e.entry];exact path
    · rw [e.caller];exact branch.2

theorem depleted (e : Loaded load a) (d : Reply a s 190) (good : a.x.Enough)
    (missing : a.x.payload = 0) (fail : a.x.allocation.payload = 0) :
    ∃ z, Runs a (exhaustedLog a.b ++ exitLog a.b) s z ∧
      Done (BitVec.ofNat 64 a.x.answer.status) a a.x.answer.state z := by
  obtain ⟨v⟩ := e.input.valid
  have state := d.data
  rw [Input.exhausted v fail] at state
  rw [Input.failed good missing fail]
  exact exhaustedExit e d.base state

end Quic.CryptoOut.RISCV64
