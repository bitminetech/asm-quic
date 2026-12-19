import Proofs.QuicCryptoOutX86Resumed
import Proofs.QuicCryptoOutPayload
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def replyLog (p : Buffers) : List Event :=
  [⟨p.entry + 104, 5, [(.read, frameBase p + 24,8)]⟩,
   ⟨p.entry + 109, 3, []⟩,
   ⟨p.entry + 112, 2, []⟩]

theorem replyScope (e : Loaded load a) :
    Scoped os.profile a.b (replyLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  refine Scoped.cons (g.observed (d := 104) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 24,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 24 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 109) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 112) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure Reply (a : Invocation os) (s : Cpu) (pc : Nat) : Prop where
  base : Base a s pc
  held : Held a s
  data : Mirror a.b.extent (view (bytes s.mem) a.b.state) a.x.acquired
  pointer : s.regs.rax = BitVec.ofNat 64 a.x.allocation.payload

theorem extentBound (e : Loaded load a) : a.x.size ≤ 2^64 := by
  have h : a.b.state.toNat + a.b.extent ≤ 2^64 := e.geometry.state
  rw [← e.input.extent];omega

theorem reply (e : Loaded load a) (d : Resumed a s) :
    ∃ z, Runs a (replyLog a.b) s z ∧
      Reply a z (if a.x.allocation.payload = 0 then 233 else 114) := by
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
  have val : s.mem.readSize .q (a.b.allocRequest os.profile + 8) = BitVec.ofNat 64 a.x.allocation.payload :=
    (read_word _ _ cell.fit).trans d.data.1
  let u27 := op488b442418 s
  have r26 := site26 e p
  have p27 : At a u27 109 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u28 := op4885c0 u27
  have r27 := site27 e p27
  have p28 : At a u28 112 := by
    refine ⟨?_,p27.live,p27.frame⟩
    change u27.rip + 3 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  have run := r26.append (r27)
  simp only [observe,p.pc,p27.pc,List.cons_append,List.nil_append] at run
  have loaded : u27.regs.rax = BitVec.ofNat 64 a.x.allocation.payload := by
    change s.mem.readSize .q (s.regs.rsp+24) = _
    rw [h.sp,←outputAddr os,val]
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,h.sp,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
  have r := site28 e p28
  have cond : Cc.e.eval u28.flags = decide (a.x.allocation.payload = 0) := by
    change Cc.e.eval (Flags.logic .q u27.regs.rax u27.undefBit.1 u27.flags) = _
    rw [testZero,loaded];exact zero
  let dest := a.b.entry + BitVec.ofNat 64 (if a.x.allocation.payload = 0 then 233 else 114)
  let z := {u28 with rip := dest}
  have jump : op7477 u28 = z := by
    unfold op7477 z dest
    rw [cond,p28.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 112#64 + 2 + 119 = a.b.entry + BitVec.ofNat 64 233 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 233 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p28.pc] at r
  have keepAll (pc : Nat) :
      Reply a {u28 with rip := a.b.entry + BitVec.ofNat 64 pc} pc := by
    let u := {u28 with rip := a.b.entry + BitVec.ofNat 64 pc}
    have kept : Held a u := ⟨c.bank,c.state,c.msg,c.slot,c.tls,c.ambient,c.r14,c.r15⟩
    exact ⟨kept.base ⟨rfl,p28.live,p28.frame⟩ h.sp,kept,d.data.2,loaded⟩
  exact ⟨z,run.append r,keepAll _⟩

theorem depleted (e : Loaded load a) (d : Reply a s 233) (good : a.x.Enough)
    (missing : a.x.payload = 0) (fail : a.x.allocation.payload = 0) :
    ∃ z, Runs a (exhaustedLog a.b ++ exitLog a.b) s z ∧
      Done (BitVec.ofNat 64 a.x.answer.status) a a.x.answer.state z := by
  obtain ⟨v⟩ := e.input.valid
  have state := d.data
  rw [Input.exhausted v fail] at state
  rw [Input.failed good missing fail]
  exact exhaustedExit e d.base state

end Quic.CryptoOut.X86_64
