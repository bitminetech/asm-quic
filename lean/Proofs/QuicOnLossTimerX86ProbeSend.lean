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

def probeSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 168, 3, []⟩,
   ⟨p.entry + 171, 5, [(.write, frameBase p + 48,8)]⟩,
   ⟨p.entry + 176, 5, []⟩,
   ⟨p.entry + 181, 5, []⟩,
   ⟨p.entry + 186, 5, [(.write, frameBase p - 8,8)]⟩]

theorem probeSendScope (e : Loaded load a) :
    Scoped os.profile a.b (probeSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 168) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 171) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 48,8) from .inr (frameStore e 48 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 176) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 181) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 186) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b - 8,8) from .inr (callWord e).write))) ?_
  exact Scoped.empty

theorem probeSend (e : Loaded load a) (z : SpaceEnv a)
    (c : Ready a s 168) (value : s.regs.rbp = x)
    (valid : Space.Registered.validIndex x) :
    ∃ t, Runs a (probeSendLog a.b) s t ∧ Depart a .probe x s t := by
  have lo := e.geometry.pnInput
  have bank : Saved a (bytes s.mem) := c.bank
  have p := c.here
  let u46 := op4889ee s
  have r45 := site45 e p
  have p46 : At a u46 171 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have addr : s.regs.rsp + 48 = a.b.pnInput os.profile := by rw [c.sp,pnInputAddr]
  let u47 := op4889742430 u46
  have r46 := site46 e p46
  have writtenInput : u47.mem = s.mem.writeSize .q (a.b.pnInput os.profile) x := by
    change s.mem.writeSize .q (s.regs.rsp + 48) (s.regs.rbp) = _
    rw [addr,value]
  obtain ⟨fr,bytes0⟩ := store_at e p.frame (.inr lo.write) writtenInput
  have p47 : At a u47 176 := by
    refine ⟨?_,p.live,fr⟩
    change u46.rip + 5 = _
    rw [p46.pc,BitVec.add_assoc];rfl
  have bank0 := bank.store e (localInput e) x
  have view0 := c.view.stack e.geometry lo.read x
  let u48 := op488d7c2430 u47
  have r47 := site47 e p47
  have p48 : At a u48 181 := by
    refine ⟨?_,p47.live,p47.frame⟩
    change u47.rip + 5 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  let u49 := op488d742438 u48
  have r48 := site48 e p48
  have p49 : At a u49 186 := by
    refine ⟨?_,p48.live,p48.frame⟩
    change u48.rip + 5 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  let t := ope8b1e7ffff u49
  have target : u49.rip+5+(-6223) = a.b.child .space := by
    rw [p49.pc];exact target4 e
  have r49 := site49 e p49 (by
    rw [target]
    exact (z.executable _ (show (spaceCode a.b).Contains (a.b.child .space) by
      simp [spaceCode,Region.Contains])).2)
  have link : u49.rip+5 = a.b.resume os.profile 4 := by
    rw [p49.pc,resume4,BitVec.add_assoc];rfl
  have cell := callWord e
  have stk : u49.regs.rsp = frameBase a.b := c.sp
  have ptr : t.regs.rsp = frameBase a.b-8 := by change u49.regs.rsp-8 = _;rw [stk]
  have outMem : t.mem = u49.mem.writeSize .q (frameBase a.b-8) (a.b.resume os.profile 4) := by
    change u49.mem.writeSize .q (u49.regs.rsp-8) (u49.rip+5) = _
    rw [stk,link]
  obtain ⟨fr1,bytes1⟩ := store_at e p49.frame (.inr cell.write) outMem
  change bytes t.mem = written (bytes u47.mem) _ _ at bytes1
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
  have bank1 := bank0.store e (callLocal e) (a.b.resume os.profile 4)
  have view1 := view0.stack e.geometry cell.read (a.b.resume os.profile 4)
  rw [←bytes1] at bank1 view1
  have run := r45.append (r46.append (r47.append (r48.append (r49))))
  have stack : u46.regs.rsp = frameBase a.b := c.sp
  simp only [observe,p.pc,p46.pc,p47.pc,p48.pc,p49.pc,Ea.addr,Ea.offset,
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
