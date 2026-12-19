import Proofs.QuicOnLossTimerX86Call
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

def selectedSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 387, 5, [(.write, frameBase p + 48,8)]⟩,
   ⟨p.entry + 392, 5, []⟩,
   ⟨p.entry + 397, 5, []⟩,
   ⟨p.entry + 402, 5, [(.write, frameBase p - 8,8)]⟩]

theorem selectedSendScope (e : Loaded load a) :
    Scoped os.profile a.b (selectedSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 387) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 48,8) from .inr (frameStore e 48 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 392) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 397) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 402) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b - 8,8) from .inr (callWord e).write))) ?_
  exact Scoped.empty

theorem selectedSend (e : Loaded load a) (z : SpaceEnv a)
    (c : Ready a s 387) (value : s.regs.r13 = x)
    (valid : Space.Registered.validIndex x) :
    ∃ t, Runs a (selectedSendLog a.b) s t ∧ Depart a .selected x s t := by
  have lo := e.geometry.pnInput
  have bank : Saved a (bytes s.mem) := c.bank
  have p := c.here
  have addr : s.regs.rsp + 48 = a.b.pnInput os.profile := by rw [c.sp,pnInputAddr]
  let u100 := op4c896c2430 s
  have r99 := site99 e p
  have writtenInput : u100.mem = s.mem.writeSize .q (a.b.pnInput os.profile) x := by
    change s.mem.writeSize .q (s.regs.rsp + 48) (s.regs.r13) = _
    rw [addr,value]
  obtain ⟨fr,bytes0⟩ := store_at e p.frame (.inr lo.write) writtenInput
  have p100 : At a u100 392 := by
    refine ⟨?_,p.live,fr⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have bank0 := bank.store e (localInput e) x
  have view0 := c.view.stack e.geometry lo.read x
  let u101 := op488d7c2430 u100
  have r100 := site100 e p100
  have p101 : At a u101 397 := by
    refine ⟨?_,p100.live,p100.frame⟩
    change u100.rip + 5 = _
    rw [p100.pc,BitVec.add_assoc]
    rfl
  let u102 := op488d742438 u101
  have r101 := site101 e p101
  have p102 : At a u102 402 := by
    refine ⟨?_,p101.live,p101.frame⟩
    change u101.rip + 5 = _
    rw [p101.pc,BitVec.add_assoc]
    rfl
  let t := ope8d9e6ffff u102
  have target : u102.rip+5+(-6439) = a.b.child .space := by
    rw [p102.pc];exact target7 e
  have r102 := site102 e p102 (by
    rw [target]
    exact (z.executable _ (show (spaceCode a.b).Contains (a.b.child .space) by
      simp [spaceCode,Region.Contains])).2)
  have link : u102.rip+5 = a.b.resume os.profile 7 := by
    rw [p102.pc,resume7,BitVec.add_assoc];rfl
  have cell := callWord e
  have stk : u102.regs.rsp = frameBase a.b := c.sp
  have ptr : t.regs.rsp = frameBase a.b-8 := by change u102.regs.rsp-8 = _;rw [stk]
  have outMem : t.mem = u102.mem.writeSize .q (frameBase a.b-8) (a.b.resume os.profile 7) := by
    change u102.mem.writeSize .q (u102.regs.rsp-8) (u102.rip+5) = _
    rw [stk,link]
  obtain ⟨fr1,bytes1⟩ := store_at e p102.frame (.inr cell.write) outMem
  change bytes t.mem = written (bytes u100.mem) _ _ at bytes1
  rw [bytes0] at bytes1
  have index : t.mem.readSize .q (a.b.pnInput os.profile) = x := by
    rw [read_word _ _ lo.fit,bytes1,wordPreserved _ _ _ _ ?_,wordWritten]
    left
    have low := callLocal e
    unfold Local at low
    rw [e.geometry.pn_input_nat,← frame_eq _ os]
    have below : (frameBase a.b - 8).toNat + 8 ≤ (frameBase a.b).toNat := by
      have g := e.geometry
      have fit := g.below
      rw [frame_eq _ os]
      have rel := g.fp_nat
      have len : Registered.frame os.profile = 120 := by cases os <;> rfl
      have borrow : 8 ≤ borrowed os.profile := by cases os <;> decide +kernel
      unfold writable at fit
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 8 ≤ _;omega)]
      change _ - 8 + 8 ≤ _
      omega
    omega
  have bank1 := bank0.store e (callLocal e) (a.b.resume os.profile 7)
  have view1 := view0.stack e.geometry cell.read (a.b.resume os.profile 7)
  rw [←bytes1] at bank1 view1
  have run := r99.append (r100.append (r101.append (r102)))
  have stack : s.regs.rsp = frameBase a.b := c.sp
  simp only [observe,p.pc,p100.pc,p101.pc,p102.pc,Ea.addr,Ea.offset,
    Regs.get,Size.bytes,stack,stk,List.cons_append,List.nil_append,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
  refine ⟨t,run,⟨⟨fr1,valid,target,?_,?_,p.live,?_,?_,?_,index⟩,
    ⟨bank1,view1,c.state,c.conn,c.ambient⟩,⟨rfl,rfl,rfl,rfl⟩⟩⟩
  · rw [ptr,read_word _ _ cell.fit,bytes1,wordWritten];rfl
  · rw [ptr,Buffers.childSP,frame_eq _ os,show os.profile.stack = 8 by cases os <;> rfl];rfl
  · exact (congrArg Prod.fst c.ambient).trans e.direction
  · change s.regs.rsp + 48 = _
    exact addr
  · change s.regs.rsp + 56 = _
    rw [c.sp,pnOutputAddr]

end Quic.OnLossTimer.X86_64
