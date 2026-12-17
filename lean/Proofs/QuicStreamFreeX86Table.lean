import Proofs.QuicStreamFreeX86Staged
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 400000

variable {m : Bytes} {i j : Nat} {v : Address}

structure TableCall (a : Invocation os) (s : Cpu) (m : Bytes) (base ret v : Address) : Prop extends Held a m s where
  pc : s.rip = base
  link : s.mem.readSize .q s.regs.rsp = ret
  stack : s.regs.rsp = (buffers a).sp - 128
  table : s.regs.rdi = (ptr (buffers a) 928)
  arg : s.regs.rsi = (inputCell (buffers a))
  out : s.regs.rdx = (outputCell (buffers a))
  conn : s.regs.r12 = ptr (buffers a) a.input.layout.conn
  input : wordAt (bytes s.mem) (inputCell (buffers a)) = v

variable {base ret result : Address}

theorem TableCall.ready (e : Loaded load a) (c : TableCall a s m base ret v)
    (d : Directory a.input.layout m a.input.heap.start) :
    LookupReady a s base ret (ptr (buffers a) 928) (inputCell (buffers a))
      (BitVec.ofNat 64 a.input.layout.table) v := by
  have fit : StreamAt.metadataOffset + 8 ≤ (buffers a).extent := by
    have high : 944 ≤ (buffers a).extent := a.input.room.metadata
    unfold StreamAt.metadataOffset
    omega
  have table := c.read e fit
  rw [d.header.streamTable] at table
  have df : s.flags.df = false := (congrArg Prod.fst c.ambient).trans e.directionClear
  refine ⟨c.frame,c.live,c.pc,c.link,c.stack,df,c.state,c.table,c.arg,c.out,table,?_⟩
  exact (read_word _ _ (inputCell_fit e).fit).trans c.input

theorem TableCall.back (e : Loaded load a) (c : TableCall a s m base ret v)
    (post : Looked a s t ret result) :
    Control a m t ∧ t.rip = ret ∧
      t.mem.readSize .q (outputCell (buffers a)) = result ∧
      (Wanted a s → Wanted a t) := by
  have h := c.resume e c.stack post
  have kept := post.kept
  simp only [Quic.ConnAt.X86_64.nonvolatile,Prod.mk.injEq] at kept
  exact ⟨⟨h.frame,h.view,h.spill,h.live,h.ambient,h.sp,h.state,h.stream,
    kept.2.2.1.trans c.conn⟩,h.pc,h.result,fun wanted => kept.2.2.2.1.trans wanted⟩

theorem At.move {d d' : Nat} (h : At a s d) (pc : t.rip = (buffers a).entry + BitVec.ofNat 64 d')
    (live : t.ms = s.ms) (mem : t.mem = s.mem) : At a t d' := by
  refine ⟨pc,live.trans h.live,?_⟩
  unfold Framed
  rw [mem]
  exact h.frame

theorem Held.move (h : Held a m s) (mem : t.mem = s.mem)
    (live : t.ms = s.ms) (ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s)
    (state : t.regs.r15 = s.regs.r15) (stream : t.regs.rbp = s.regs.rbp) : Held a m t := by
  refine ⟨?_,?_,?_,live.trans h.live,ambient.trans h.ambient,state.trans h.state,stream.trans h.stream⟩
  · unfold Framed
    rw [mem]
    exact h.frame
  · rw [mem]; exact h.view
  · rw [mem]; exact h.spill

theorem index_site (e : Loaded load a) :
    a.calls.index.actualCall = (buffers a).entry + BitVec.ofNat 64 168 := by
  rw [e.link.indexPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  cases os <;> rfl

theorem index_setup (e : Loaded load a) (h : Staged a m s 151 v) :
    ∃ t, Runs a ((reverseLog (buffers a)).drop 3) s t ∧
      TableCall a t m a.calls.index.actualEntry (a.calls.index.actualCall + 5) v ∧
      (Wanted a s → Wanted a t) := by
  let c := h.control
  have p41 : At a s 151 := c.atPC h.pc
  let u42 : Cpu := {s with regs := {s.regs with rdi := s.regs.r15 + 928}, rip := s.rip+7}
  have r41 := site41 e p41
  have p42 : At a u42 158 := by
    refine p41.move ?_ rfl rfl
    change s.rip + 7 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  let u43 : Cpu := {u42 with regs := {u42.regs with rsi := u42.regs.rsp + 32}, rip := u42.rip+5}
  have r42 := site42 e p42
  have p43 : At a u43 163 := by
    refine p42.move ?_ rfl rfl
    change u42.rip + 5 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  let u44 : Cpu := {u43 with regs := {u43.regs with rdx := u43.regs.rsp + 40}, rip := u43.rip+5}
  have r43 := site43 e p43
  have p44 : At a u44 168 := by
    refine p43.move ?_ rfl rfl
    change u43.rip + 5 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  let u45 : Cpu := {u44 with regs := {u44.regs with rsp := u44.regs.rsp-8}, mem := u44.mem.writeSize .q (u44.regs.rsp-8) (u44.rip+5), rip := u44.rip+5+(-45581)}
  have target : u44.rip+5+(-45581) = (buffers a).indexEntry := by
    rw [p44.pc]; exact index_target e
  have r44 := site44 e p44 (by
    rw [target]
    have h := (e.codeExecutable _ (Part.member .index _ _) _
      (e.geometry.site .index (d := 0) (by rw [(sizes os (buffers a)).index]; decide))).2
    simpa [Part.region,Buffers.index] using h)
  have held : Held a m u44 := c.held.move rfl rfl rfl rfl rfl
  obtain ⟨post,sp,link,arg⟩ := held.push_link e c.sp (u44.rip+5+(-45581))
  have arg0 : u44.regs.rdi = ptr (buffers a) 928 := by
    change s.regs.r15 + 928 = _
    rw [c.state]; rfl
  have ret : u44.rip + 5 = a.calls.index.actualCall + 5 := by rw [p44.pc,index_site e]
  have input : wordAt (bytes u45.mem) (inputCell (buffers a)) = v := arg.trans h.arg
  have ready : TableCall a u45 m a.calls.index.actualEntry (a.calls.index.actualCall+5) v :=
    ⟨post,target,link.trans ret,sp,arg0,congrArg (·+32) c.sp,congrArg (·+40) c.sp,c.conn,input⟩
  refine ⟨u45,?_,ready,fun w => w⟩
  · have run := (((r41.append r42).append r43).append r44)
    have callsp : u44.regs.rsp-8#64 = (buffers a).sp - 128 := sp
    simp [observe] at run
    simp only [p41.pc,p42.pc,p43.pc,p44.pc,callsp] at run
    exact run

theorem slot_site (e : Loaded load a) :
    a.calls.slot.actualCall = (buffers a).entry + BitVec.ofNat 64 236 := by
  rw [e.link.slotPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  cases os <;> rfl

theorem slot_setup (e : Loaded load a) (h : Staged a m s 219 v) :
    ∃ t, Runs a ((seekLog (buffers a)).drop 4) s t ∧
      TableCall a t m a.calls.slot.actualEntry (a.calls.slot.actualCall + 5) v ∧
      (Wanted a s → Wanted a t) := by
  let c := h.control
  have p56 : At a s 219 := c.atPC h.pc
  let u57 : Cpu := {s with regs := {s.regs with rdi := s.regs.r15 + 928}, rip := s.rip+7}
  have r56 := site56 e p56
  have p57 : At a u57 226 := by
    refine p56.move ?_ rfl rfl
    change s.rip + 7 = _
    rw [p56.pc,BitVec.add_assoc]
    rfl
  let u58 : Cpu := {u57 with regs := {u57.regs with rsi := u57.regs.rsp + 32}, rip := u57.rip+5}
  have r57 := site57 e p57
  have p58 : At a u58 231 := by
    refine p57.move ?_ rfl rfl
    change u57.rip + 5 = _
    rw [p57.pc,BitVec.add_assoc]
    rfl
  let u59 : Cpu := {u58 with regs := {u58.regs with rdx := u58.regs.rsp + 40}, rip := u58.rip+5}
  have r58 := site58 e p58
  have p59 : At a u59 236 := by
    refine p58.move ?_ rfl rfl
    change u58.rip + 5 = _
    rw [p58.pc,BitVec.add_assoc]
    rfl
  let u60 : Cpu := {u59 with regs := {u59.regs with rsp := u59.regs.rsp-8}, mem := u59.mem.writeSize .q (u59.regs.rsp-8) (u59.rip+5), rip := u59.rip+5+(-45681)}
  have target : u59.rip+5+(-45681) = (buffers a).slotEntry := by
    rw [p59.pc]; exact slot_target e
  have r59 := site59 e p59 (by
    rw [target]
    have h := (e.codeExecutable _ (Part.member .slot _ _) _
      (e.geometry.site .slot (d := 0) (by rw [(sizes os (buffers a)).slot]; decide))).2
    simpa [Part.region,Buffers.slot] using h)
  have held : Held a m u59 := c.held.move rfl rfl rfl rfl rfl
  obtain ⟨post,sp,link,arg⟩ := held.push_link e c.sp (u59.rip+5+(-45681))
  have arg0 : u59.regs.rdi = ptr (buffers a) 928 := by
    change s.regs.r15 + 928 = _
    rw [c.state]; rfl
  have ret : u59.rip + 5 = a.calls.slot.actualCall + 5 := by rw [p59.pc,slot_site e]
  have input : wordAt (bytes u60.mem) (inputCell (buffers a)) = v := arg.trans h.arg
  have ready : TableCall a u60 m a.calls.slot.actualEntry (a.calls.slot.actualCall+5) v :=
    ⟨post,target,link.trans ret,sp,arg0,congrArg (·+32) c.sp,congrArg (·+40) c.sp,c.conn,input⟩
  refine ⟨u60,?_,ready,fun w => w⟩
  · have run := (((r56.append r57).append r58).append r59)
    have callsp : u59.regs.rsp-8#64 = (buffers a).sp - 128 := sp
    simp [observe] at run
    simp only [p56.pc,p57.pc,p58.pc,p59.pc,callsp] at run
    exact run

end Quic.StreamFree.X86_64
