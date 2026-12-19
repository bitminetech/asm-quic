import Proofs.QuicCryptoOutARM64Resumed
import Proofs.QuicCryptoOutPayload
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def replyLog (p : Buffers) : List Event :=
  [⟨p.entry + 108, 4, [(.read, frameBase p + 104,8)]⟩,
   ⟨p.entry + 112, 4, []⟩]

theorem replyScope (e : Loaded load a) :
    Scoped os.profile a.b (replyLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (g.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 104,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 104 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure Reply (a : Invocation os) (s : State) (pc : Nat) : Prop where
  base : Base a s pc
  held : Held a s
  data : Mirror a.b.extent (view (bytes s.mem) a.b.state) a.x.acquired
  pointer : reg s 9 = BitVec.ofNat 64 a.x.allocation.payload

theorem extentBound (e : Loaded load a) : a.x.size ≤ 2^64 := by
  have h : a.b.state.toNat + a.b.extent ≤ 2^64 := e.geometry.state
  rw [← e.input.extent];omega

theorem reply (e : Loaded load a) (d : Resumed a s) :
    ∃ z, Runs a (replyLog a.b) s z ∧
      Reply a z (if a.x.allocation.payload = 0 then 236 else 116) := by
  have c := d.held
  have h := d.base
  have p := h.here
  have cell : Cell os.profile a.b (a.b.allocRequest os.profile + 8) :=
    ⟨Geometry.inStack e.geometry.output.1,e.geometry.output.1,
     subvalid e.geometry.scratch e.geometry.output.1,e.geometry.output.2.2⟩
  obtain ⟨v⟩ := e.input.valid
  have small := Input.allocationBound v (extentBound e)
  have zero : decide (BitVec.ofNat 64 a.x.allocation.payload = 0#64) =
      decide (a.x.allocation.payload = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    try rfl
  have val : s.mem.read64 (a.b.allocRequest os.profile + 8) = BitVec.ofNat 64 a.x.allocation.payload :=
    (read_word _ _ cell.fit).trans d.data.1
  let u28 := opf94037e9 s
  have r27 := site27 e p (aligned_sp e h.sp) (by rw [h.sp,←outputAddr os];exact p.frame.read e _ _ (.inr (.inr (.inr cell.read))))
  have p28 : At a u28 112 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r27
  have loaded : reg u28 9 = BitVec.ofNat 64 a.x.allocation.payload := by
    change s.mem.read64 (s.sp+104) = _
    rw [h.sp,←outputAddr os,val]
  simp only [observe,h.sp] at run
  have r := site28 e p28
  have cond : (reg u28 9 == 0#64) = decide (a.x.allocation.payload = 0) := by
    rw [loaded,← zero]
    apply Bool.eq_iff_iff.mpr
    simp
  let dest := a.b.entry + BitVec.ofNat 64 (if a.x.allocation.payload = 0 then 236 else 116)
  let z := {u28 with pc := dest}
  have jump : opb40003e9 u28 = z := by
    unfold opb40003e9 z dest
    rw [cond,p28.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  have keepAll (pc : Nat) :
      Reply a {u28 with pc := a.b.entry + BitVec.ofNat 64 pc} pc := by
    let u := {u28 with pc := a.b.entry + BitVec.ofNat 64 pc}
    have kept : Held a u := ⟨c.bank,c.state,c.msg,c.slot,c.tls,c.count,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩
    exact ⟨kept.base ⟨rfl,p28.live,p28.frame⟩ h.sp,kept,d.data.2,loaded⟩
  exact ⟨z,run.append r,keepAll _⟩

theorem depleted (e : Loaded load a) (d : Reply a s 236) (good : a.x.Enough)
    (missing : a.x.payload = 0) (fail : a.x.allocation.payload = 0) :
    ∃ z, Runs a (exhaustedLog a.b ++ exitLog a.b) s z ∧
      Done (BitVec.ofNat 64 a.x.answer.status) a a.x.answer.state z := by
  obtain ⟨v⟩ := e.input.valid
  have state := d.data
  rw [Input.exhausted v fail] at state
  rw [Input.failed good missing fail]
  exact exhaustedExit e d.base state

end Quic.CryptoOut.ARM64
