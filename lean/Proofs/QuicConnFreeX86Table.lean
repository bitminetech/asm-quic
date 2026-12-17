import Proofs.QuicConnFreeX86Stage
import Proofs.QuicConnFreeX86Fetch
import Proofs.QuicConnFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {i j : Nat} {v : Address}

structure TableCall (a : Invocation os) (s : Cpu) (m : Bytes) (base ret v : Address) : Prop extends Held a m s where
  pc : s.rip = base
  link : s.mem.readSize .q s.regs.rsp = ret
  stack : s.regs.rsp = (buffers a).sp - 128
  table : s.regs.rdi = (ptr (buffers a) 928)
  arg : s.regs.rsi = (inputCell (buffers a))
  out : s.regs.rdx = (outputCell (buffers a))
  input : wordAt (bytes s.mem) (inputCell (buffers a)) = v

variable {base ret result : Address}

theorem TableCall.ready (e : Loaded load a) (c : TableCall a s m base ret v)
    (d : readLE m StreamAt.metadataOffset 8 = a.input.layout.base.table) :
    LookupReady a s base ret (ptr (buffers a) 928) (inputCell (buffers a))
      (BitVec.ofNat 64 a.input.layout.base.table) v := by
  have fit : StreamAt.metadataOffset + 8 ≤ (buffers a).extent := by
    have high : 944 ≤ (buffers a).extent := a.input.room.metadata
    unfold StreamAt.metadataOffset
    omega
  have table := c.read e fit
  rw [d] at table
  have df : s.flags.df = false := (congrArg Prod.fst c.ambient).trans e.directionClear
  refine ⟨c.frame,c.live,c.pc,c.link,c.stack,df,c.state,c.table,c.arg,c.out,table,?_⟩
  exact (read_word _ _ (inputCell_fit e).fit).trans c.input

theorem At.move {d d' : Nat} (h : At a s d) (pc : t.rip = (buffers a).entry + BitVec.ofNat 64 d')
    (live : t.ms = s.ms) (mem : t.mem = s.mem) : At a t d' := by
  refine ⟨pc,live.trans h.live,?_⟩
  unfold Framed
  rw [mem]
  exact h.frame

theorem Held.move (h : Held a m s) (mem : t.mem = s.mem)
    (live : t.ms = s.ms) (ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s)
    (state : t.regs.r15 = s.regs.r15) (conn : t.regs.rbx = s.regs.rbx) : Held a m t := by
  refine ⟨?_,?_,?_,live.trans h.live,ambient.trans h.ambient,state.trans h.state,conn.trans h.conn⟩
  · unfold Framed
    rw [mem]
    exact h.frame
  · rw [mem]; exact h.view
  · rw [mem]; exact h.spill

theorem slot_site (e : Loaded load a) :
    a.calls.slot.actualCall = (buffers a).entry + BitVec.ofNat 64 279 := by
  rw [e.link.slotPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  cases os <;> rfl

theorem slot_setup (e : Loaded load a) (h : Staged a m s 262 v) :
    ∃ t, Runs a ((slotCall (buffers a)).drop 1) s t ∧
      TableCall a t m a.calls.slot.actualEntry (a.calls.slot.actualCall + 5) v := by
  let c := h.control
  have p59 : At a s 262 := c.atPC h.pc
  let u60 : Cpu := {s with regs := {s.regs with rdi := s.regs.r15 + 928}, rip := s.rip+7}
  have r59 := site59 e p59
  have p60 : At a u60 269 := by
    refine p59.move ?_ rfl rfl
    change s.rip + 7 = _
    rw [p59.pc,BitVec.add_assoc]
    rfl
  let u61 : Cpu := {u60 with regs := {u60.regs with rsi := u60.regs.rsp + 32}, rip := u60.rip+5}
  have r60 := site60 e p60
  have p61 : At a u61 274 := by
    refine p60.move ?_ rfl rfl
    change u60.rip + 5 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl
  let u62 : Cpu := {u61 with regs := {u61.regs with rdx := u61.regs.rsp + 40}, rip := u61.rip+5}
  have r61 := site61 e p61
  have p62 : At a u62 279 := by
    refine p61.move ?_ rfl rfl
    change u61.rip + 5 = _
    rw [p61.pc,BitVec.add_assoc]
    rfl
  let u63 : Cpu := {u62 with regs := {u62.regs with rsp := u62.regs.rsp-8}, mem := u62.mem.writeSize .q (u62.regs.rsp-8) (u62.rip+5), rip := u62.rip+5+(-38252)}
  have target : u62.rip+5+(-38252) = (buffers a).slotEntry := by
    rw [p62.pc]; exact slot_target e
  have r62 := site62 e p62 (by
    rw [target]
    have h := (e.codeExecutable _ (Part.member .slot _ _) _
      (e.geometry.site .slot (d := 0) (by rw [(sizes os (buffers a)).slot]; decide))).2
    simpa [Part.region,Buffers.slot] using h)
  have held : Held a m u62 := c.held.move rfl rfl rfl rfl rfl
  obtain ⟨post,sp,link,arg⟩ := held.push_link e c.sp (u62.rip+5+(-38252))
  have arg0 : u62.regs.rdi = ptr (buffers a) 928 := by
    change s.regs.r15 + 928 = _
    rw [c.state]; rfl
  have ret : u62.rip + 5 = a.calls.slot.actualCall + 5 := by rw [p62.pc,slot_site e]
  have input : wordAt (bytes u63.mem) (inputCell (buffers a)) = v := arg.trans h.arg
  have ready : TableCall a u63 m a.calls.slot.actualEntry (a.calls.slot.actualCall+5) v :=
    ⟨post,target,link.trans ret,sp,arg0,congrArg (·+32) c.sp,congrArg (·+40) c.sp,input⟩
  refine ⟨u63,?_,ready⟩
  · have run := (((r59.append r60).append r61).append r62)
    have callsp : u62.regs.rsp-8#64 = (buffers a).sp - 128 := sp
    simp [observe] at run
    simp only [p59.pc,p60.pc,p61.pc,p62.pc,callsp] at run
    exact run

theorem get_slot (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 257)
    (d : readLE m StreamAt.metadataOffset 8 = a.input.layout.base.table)
    (valid : i < a.input.layout.streams) (x : s.regs.r12 = BitVec.ofNat 64 i) :
    ∃ t, Runs a (slotCall (buffers a) ++ slotLog (buffers a)) s t ∧
      Control a m t ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 284 ∧
      t.mem.readSize .q (outputCell (buffers a)) = BitVec.ofNat 64 (a.input.layout.base.slot i) := by
  obtain ⟨y,r1,staged⟩ := stage_slot e c pc x
  obtain ⟨z,r2,call⟩ := slot_setup e staged
  obtain ⟨t,r3,ok⟩ := slot_run e valid (call.ready e d)
  have h := call.resume e call.stack ok
  have ret := h.pc
  rw [slot_site e,BitVec.add_assoc] at ret
  have path := r1.append r2
  rw [List.take_append_drop] at path
  exact ⟨t,path.append r3,⟨h.frame,h.view,h.spill,h.live,h.ambient,h.sp,h.state,h.conn⟩,ret,h.result⟩

end Quic.ConnFree.X86_64
