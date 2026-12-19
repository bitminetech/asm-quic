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

def keysSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 334, 5, []⟩,
   ⟨p.entry + 339, 5, [(.write, frameBase p + 48,8)]⟩,
   ⟨p.entry + 344, 5, []⟩,
   ⟨p.entry + 349, 5, []⟩,
   ⟨p.entry + 354, 5, [(.write, frameBase p - 8,8)]⟩]

theorem keysSendScope (e : Loaded load a) :
    Scoped os.profile a.b (keysSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 334) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 339) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 48,8) from .inr (frameStore e 48 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 344) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 349) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 354) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b - 8,8) from .inr (callWord e).write))) ?_
  exact Scoped.empty

theorem keysSend (e : Loaded load a) (z : SpaceEnv a)
    (c : Ready a s 334) (value : 1 = x)
    (valid : Space.Registered.validIndex x) :
    ∃ t, Runs a (keysSendLog a.b) s t ∧ Depart a .keys x s t := by
  have lo := e.geometry.pnInput
  have bank : Saved a (bytes s.mem) := c.bank
  have p := c.here
  let u87 := opbe01000000 s
  have r86 := site86 e p
  have p87 : At a u87 339 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have addr : s.regs.rsp + 48 = a.b.pnInput os.profile := by rw [c.sp,pnInputAddr]
  let u88 := op4889742430 u87
  have r87 := site87 e p87
  have writtenInput : u88.mem = s.mem.writeSize .q (a.b.pnInput os.profile) x := by
    change s.mem.writeSize .q (s.regs.rsp + 48) (1) = _
    rw [addr,value]
  obtain ⟨fr,bytes0⟩ := store_at e p.frame (.inr lo.write) writtenInput
  have p88 : At a u88 344 := by
    refine ⟨?_,p.live,fr⟩
    change u87.rip + 5 = _
    rw [p87.pc,BitVec.add_assoc];rfl
  have bank0 := bank.store e (localInput e) x
  have view0 := c.view.stack e.geometry lo.read x
  let u89 := op488d7c2430 u88
  have r88 := site88 e p88
  have p89 : At a u89 349 := by
    refine ⟨?_,p88.live,p88.frame⟩
    change u88.rip + 5 = _
    rw [p88.pc,BitVec.add_assoc]
    rfl
  let u90 := op488d742438 u89
  have r89 := site89 e p89
  have p90 : At a u90 354 := by
    refine ⟨?_,p89.live,p89.frame⟩
    change u89.rip + 5 = _
    rw [p89.pc,BitVec.add_assoc]
    rfl
  let t := ope809e7ffff u90
  have target : u90.rip+5+(-6391) = a.b.child .space := by
    rw [p90.pc];exact target6 e
  have r90 := site90 e p90 (by
    rw [target]
    exact (z.executable _ (show (spaceCode a.b).Contains (a.b.child .space) by
      simp [spaceCode,Region.Contains])).2)
  have link : u90.rip+5 = a.b.resume os.profile 6 := by
    rw [p90.pc,resume6,BitVec.add_assoc];rfl
  have cell := callWord e
  have stk : u90.regs.rsp = frameBase a.b := c.sp
  have ptr : t.regs.rsp = frameBase a.b-8 := by change u90.regs.rsp-8 = _;rw [stk]
  have outMem : t.mem = u90.mem.writeSize .q (frameBase a.b-8) (a.b.resume os.profile 6) := by
    change u90.mem.writeSize .q (u90.regs.rsp-8) (u90.rip+5) = _
    rw [stk,link]
  obtain ⟨fr1,bytes1⟩ := store_at e p90.frame (.inr cell.write) outMem
  change bytes t.mem = written (bytes u88.mem) _ _ at bytes1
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
  have bank1 := bank0.store e (callLocal e) (a.b.resume os.profile 6)
  have view1 := view0.stack e.geometry cell.read (a.b.resume os.profile 6)
  rw [←bytes1] at bank1 view1
  have run := r86.append (r87.append (r88.append (r89.append (r90))))
  have stack : u87.regs.rsp = frameBase a.b := c.sp
  simp only [observe,p.pc,p87.pc,p88.pc,p89.pc,p90.pc,Ea.addr,Ea.offset,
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
