import Proofs.QuicStreamNewX86Place

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {m : Bytes} {i : Nat} {v : Address}

def connCall (p : Buffers) : List Event :=
  [⟨p.entry + 91, 7, []⟩,
   ⟨p.entry + 98, 5, []⟩,
   ⟨p.entry + 103, 5, []⟩,
   ⟨p.entry + 108, 5, [(.write, p.sp - 112, 8)]⟩]

structure OwnerCall (a : Invocation os) (s : Cpu) (m : Bytes) (base ret v : Address) : Prop extends Held a m s where
  pc : s.rip = base
  link : s.mem.readSize .q s.regs.rsp = ret
  stack : s.regs.rsp = (buffers a).sp - 112
  table : s.regs.rdi = (ptr (buffers a) 912)
  arg : s.regs.rsi = (inputCell (buffers a))
  out : s.regs.rdx = (outputCell (buffers a))
  input : wordAt (bytes s.mem) (inputCell (buffers a)) = v

variable {base ret result : Address}

theorem OwnerCall.ready (e : Loaded load a) (c : OwnerCall a s m base ret v)
    (d : readLE m ConnAt.metadataOffset 8 = ConnAt.tableOffset) :
    LookupReady a s base ret (ptr (buffers a) 912) (inputCell (buffers a))
      (BitVec.ofNat 64 ConnAt.tableOffset) v := by
  have fit : ConnAt.metadataOffset + 8 ≤ (buffers a).extent := by
    have high : 944 ≤ (buffers a).extent := (Resources.room (p := buffers a) a.input).metadata
    unfold ConnAt.metadataOffset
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

theorem conn_site (e : Loaded load a) :
    a.calls.conn.actualCall = (buffers a).entry + BitVec.ofNat 64 108 := by
  rw [e.link.connPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  cases os <;> rfl

theorem conn_setup (e : Loaded load a) (h : Staged a m s 91 v)
    (conn : s.regs.rbx = ptr (buffers a) a.input.layout.base.conn)
    (req : s.regs.rbp = (buffers a).offset)
    (slot : s.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i)) :
    ∃ t, Runs a (connCall (buffers a)) s t ∧
      OwnerCall a t m a.calls.conn.actualEntry (a.calls.conn.actualCall + 5) v ∧
      t.regs.rbp = (buffers a).offset ∧
      t.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := by
  let c := h.control
  have p24 : At a s 91 := c.atPC h.pc
  let u25 : Cpu := {s with regs := {s.regs with rdi := s.regs.r15 + 912}, rip := s.rip+7}
  have r24 := site24 e p24
  have p25 : At a u25 98 := by
    refine p24.move ?_ rfl rfl
    change s.rip + 7 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  let u26 : Cpu := {u25 with regs := {u25.regs with rsi := u25.regs.rsp + 32}, rip := u25.rip+5}
  have r25 := site25 e p25
  have p26 : At a u26 103 := by
    refine p25.move ?_ rfl rfl
    change u25.rip + 5 = _
    rw [p25.pc,BitVec.add_assoc]
    rfl
  let u27 : Cpu := {u26 with regs := {u26.regs with rdx := u26.regs.rsp + 40}, rip := u26.rip+5}
  have r26 := site26 e p26
  have p27 : At a u27 108 := by
    refine p26.move ?_ rfl rfl
    change u26.rip + 5 = _
    rw [p26.pc,BitVec.add_assoc]
    rfl
  let u28 : Cpu := {u27 with regs := {u27.regs with rsp := u27.regs.rsp-8}, mem := u27.mem.writeSize .q (u27.regs.rsp-8) (u27.rip+5), rip := u27.rip+5+(-45345)}
  have target : u27.rip+5+(-45345) = (buffers a).connEntry := by
    rw [p27.pc]; exact conn_target e
  have r27 := site27 e p27 (by
    rw [target]
    have h := (e.codeExecutable _ (Part.member .conn _ _) _
      (e.geometry.site .conn (d := 0) (by rw [(sizes os (buffers a)).conn]; decide))).2
    simpa [Part.region,Buffers.conn] using h)
  have held : Held a m u27 := (c.held conn).move rfl rfl rfl rfl rfl
  obtain ⟨post,sp,link,arg⟩ := held.push_link e c.sp (u27.rip+5+(-45345))
  have arg0 : u27.regs.rdi = ptr (buffers a) 912 := by
    change s.regs.r15 + 912 = _
    rw [c.state]; rfl
  have ret : u27.rip + 5 = a.calls.conn.actualCall + 5 := by rw [p27.pc,conn_site e]
  have input : wordAt (bytes u28.mem) (inputCell (buffers a)) = v := arg.trans h.arg
  have ready : OwnerCall a u28 m a.calls.conn.actualEntry (a.calls.conn.actualCall+5) v :=
    ⟨post,target,link.trans ret,sp,arg0,congrArg (·+32) c.sp,congrArg (·+40) c.sp,input⟩
  refine ⟨u28,?_,ready,req,slot⟩
  · have run := (((r24.append r25).append r26).append r27)
    have callsp : u27.regs.rsp-8#64 = (buffers a).sp - 112 := sp
    simp [observe] at run
    simp only [p24.pc,p25.pc,p26.pc,p27.pc,callsp] at run
    exact run

def indexCall (p : Buffers) : List Event :=
  [⟨p.entry + 219, 7, []⟩,
   ⟨p.entry + 226, 5, []⟩,
   ⟨p.entry + 231, 5, []⟩,
   ⟨p.entry + 236, 5, [(.write, p.sp - 112, 8)]⟩]

structure IndexCall (a : Invocation os) (s : Cpu) (m : Bytes) (base ret v : Address) : Prop extends Held a m s where
  pc : s.rip = base
  link : s.mem.readSize .q s.regs.rsp = ret
  stack : s.regs.rsp = (buffers a).sp - 112
  table : s.regs.rdi = (ptr (buffers a) 928)
  arg : s.regs.rsi = (inputCell (buffers a))
  out : s.regs.rdx = (outputCell (buffers a))
  input : wordAt (bytes s.mem) (inputCell (buffers a)) = v

variable {base ret result : Address}

theorem IndexCall.ready (e : Loaded load a) (c : IndexCall a s m base ret v)
    (d : readLE m StreamAt.metadataOffset 8 = a.input.layout.base.table) :
    LookupReady a s base ret (ptr (buffers a) 928) (inputCell (buffers a))
      (BitVec.ofNat 64 a.input.layout.base.table) v := by
  have fit : StreamAt.metadataOffset + 8 ≤ (buffers a).extent := by
    have high : 944 ≤ (buffers a).extent := (Resources.room (p := buffers a) a.input).metadata
    unfold StreamAt.metadataOffset
    omega
  have table := c.read e fit
  rw [d] at table
  have df : s.flags.df = false := (congrArg Prod.fst c.ambient).trans e.directionClear
  refine ⟨c.frame,c.live,c.pc,c.link,c.stack,df,c.state,c.table,c.arg,c.out,table,?_⟩
  exact (read_word _ _ (inputCell_fit e).fit).trans c.input

theorem index_site (e : Loaded load a) :
    a.calls.index.actualCall = (buffers a).entry + BitVec.ofNat 64 236 := by
  rw [e.link.indexPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  cases os <;> rfl

theorem index_setup (e : Loaded load a) (h : Staged a m s 219 v)
    (conn : s.regs.rbx = ptr (buffers a) a.input.layout.base.conn) :
    ∃ t, Runs a (indexCall (buffers a)) s t ∧
      IndexCall a t m a.calls.index.actualEntry (a.calls.index.actualCall + 5) v := by
  let c := h.control
  have p51 : At a s 219 := c.atPC h.pc
  let u52 : Cpu := {s with regs := {s.regs with rdi := s.regs.r15 + 928}, rip := s.rip+7}
  have r51 := site51 e p51
  have p52 : At a u52 226 := by
    refine p51.move ?_ rfl rfl
    change s.rip + 7 = _
    rw [p51.pc,BitVec.add_assoc]
    rfl
  let u53 : Cpu := {u52 with regs := {u52.regs with rsi := u52.regs.rsp + 32}, rip := u52.rip+5}
  have r52 := site52 e p52
  have p53 : At a u53 231 := by
    refine p52.move ?_ rfl rfl
    change u52.rip + 5 = _
    rw [p52.pc,BitVec.add_assoc]
    rfl
  let u54 : Cpu := {u53 with regs := {u53.regs with rdx := u53.regs.rsp + 40}, rip := u53.rip+5}
  have r53 := site53 e p53
  have p54 : At a u54 236 := by
    refine p53.move ?_ rfl rfl
    change u53.rip + 5 = _
    rw [p53.pc,BitVec.add_assoc]
    rfl
  let u55 : Cpu := {u54 with regs := {u54.regs with rsp := u54.regs.rsp-8}, mem := u54.mem.writeSize .q (u54.regs.rsp-8) (u54.rip+5), rip := u54.rip+5+(-45377)}
  have target : u54.rip+5+(-45377) = (buffers a).indexEntry := by
    rw [p54.pc]; exact index_target e
  have r54 := site54 e p54 (by
    rw [target]
    have h := (e.codeExecutable _ (Part.member .index _ _) _
      (e.geometry.site .index (d := 0) (by rw [(sizes os (buffers a)).index]; decide))).2
    simpa [Part.region,Buffers.index] using h)
  have held : Held a m u54 := (c.held conn).move rfl rfl rfl rfl rfl
  obtain ⟨post,sp,link,arg⟩ := held.push_link e c.sp (u54.rip+5+(-45377))
  have arg0 : u54.regs.rdi = ptr (buffers a) 928 := by
    change s.regs.r15 + 928 = _
    rw [c.state]; rfl
  have ret : u54.rip + 5 = a.calls.index.actualCall + 5 := by rw [p54.pc,index_site e]
  have input : wordAt (bytes u55.mem) (inputCell (buffers a)) = v := arg.trans h.arg
  have ready : IndexCall a u55 m a.calls.index.actualEntry (a.calls.index.actualCall+5) v :=
    ⟨post,target,link.trans ret,sp,arg0,congrArg (·+32) c.sp,congrArg (·+40) c.sp,input⟩
  refine ⟨u55,?_,ready⟩
  · have run := (((r51.append r52).append r53).append r54)
    have callsp : u54.regs.rsp-8#64 = (buffers a).sp - 112 := sp
    simp [observe] at run
    simp only [p51.pc,p52.pc,p53.pc,p54.pc,callsp] at run
    exact run

end Quic.StreamNew.X86_64
