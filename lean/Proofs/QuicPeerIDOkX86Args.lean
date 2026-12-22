import Proofs.QuicPeerIDOkX86Counts
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j k n : Nat} {m l : Mem} {q : Bool} {v p x : Val}

def argsLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+292,8,[]⟩,⟨base+300,3,[]⟩,⟨base+303,7,[]⟩,⟨base+310,7,[(.read,tls s+648,8)]⟩,
   ⟨base+317,8,[(.write,loc s 256,8)]⟩,⟨base+325,8,[(.write,loc s 264,8)]⟩,
   ⟨base+333,8,[]⟩,⟨base+341,8,[]⟩,⟨base+349,8,[]⟩,⟨base+357,5,[(.write,spillAddress s 44,8)]⟩]

structure Staged (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+333
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-344
  left : t.regs.rdi = idPtr s
  right : t.regs.rdx = expected s
  vals : Counts s t.mem

theorem stageCounts (e : Entry win base s) (h : Prepared base s t) :
    ∃ u, Path base t ((argsLog base s).take 6) u ∧ Staged base s u := by
  have pc292 := h.pc
  have p292 := single292 (s:=t) (h.stable.code e) pc292 h.live
  let z300 := op292 t
  have pc300 : z300.rip = base+300 := by change t.rip+8#64 = _;rw [pc292,BitVec.add_assoc];rfl
  have p300 := single300 (s:=z300) (h.stable.code e) pc300 h.live
  let z303 := op300 z300
  have pc303 : z303.rip = base+303 := by change z300.rip+3#64 = _;rw [pc300,BitVec.add_assoc];rfl
  have p303 := single303 (s:=z303) (h.stable.code e) pc303 h.live
  let z310 := op303 z303
  have pc310 : z310.rip = base+310 := by change z303.rip+7#64 = _;rw [pc303,BitVec.add_assoc];rfl
  have p310 := single310 (s:=z310) (h.stable.code e) pc310 h.live
  let z317 := op310 z310
  have pc317 : z317.rip = base+317 := by change z310.rip+7#64 = _;rw [pc310,BitVec.add_assoc];rfl
  rw [show z310.regs.rbp = tls s from h.bp] at p310
  have p317 := single317 (s:=z317) (h.stable.code e) pc317 h.live
  let z325 := op317 z317
  have pc325 : z325.rip = base+325 := by change z317.rip+8#64 = _;rw [pc317,BitVec.add_assoc];rfl
  have sp317 : z317.regs.rsp = s.regs.rsp-344 := h.sp
  rw [sp317] at p317
  have m325 : z325.mem = t.mem.writeSize .q (loc s 256) (BitVec.ofNat 64 (idCount s)) := by
    change t.mem.writeSize .q (z317.regs.rsp+256) t.regs.r13 = _
    rw [sp317,h.len];rfl
  have s325 : Stable s z325.mem := by rw [m325];exact h.stable.word e (by decide) _
  have p325 := single325 (s:=z325) (s325.code e) pc325 h.live
  let z333 := op325 z325
  have pc333 : z333.rip = base+333 := by change z325.rip+8#64 = _;rw [pc325,BitVec.add_assoc];rfl
  have sp325 : z325.regs.rsp = s.regs.rsp-344 := h.sp
  rw [sp325] at p325
  have val : z325.regs.rcx = BitVec.ofNat 64 (extent s) := by
    change t.mem.readSize .q (t.regs.rbp+648) = _
    rw [h.bp,show tls s + 648 = offset (tls s) 648 from rfl,h.stable.tlsWord e 648 (by decide)]
    simp [extent,offset]
  have m333 : z333.mem = argMem s t.mem := by
    change z325.mem.writeSize .q (z325.regs.rsp+264) z325.regs.rcx = _
    rw [sp325,val,m325];rfl
  have vals : Counts s z333.mem := by rw [m333];exact counts e h
  refine ⟨z333,p292.trans (p300.trans (p303.trans (p310.trans (p317.trans p325)))),
    pc333,h.live,h.df,h.sp,?_,?_,vals⟩
  · change t.regs.rsp+190 = _
    rw [h.sp];rfl
  · change t.regs.rbp+656 = _
    rw [h.bp];rfl

theorem invokeCompare (e : Entry win base s) (h : Staged base s t) :
    ∃ u, Path base t ((argsLog base s).drop 6) u ∧ Args base s u := by
  have vals := h.vals
  have pc333 := h.pc
  have p333 := single333 (s:=t) (vals.stable.code e) pc333 h.live
  let z341 := op333 t
  have pc341 : z341.rip = base+341 := by change t.rip+8#64 = _;rw [pc333,BitVec.add_assoc];rfl
  have p341 := single341 (s:=z341) (vals.stable.code e) pc341 h.live
  let z349 := op341 z341
  have pc349 : z349.rip = base+349 := by change z341.rip+8#64 = _;rw [pc341,BitVec.add_assoc];rfl
  have p349 := single349 (s:=z349) (vals.stable.code e) pc349 h.live
  let z357 := op349 z349
  have pc357 : z357.rip = base+357 := by change z349.rip+8#64 = _;rw [pc349,BitVec.add_assoc];rfl
  have ret : z357.rip+5#64 = base+362 := by rw [pc357,BitVec.add_assoc];rfl
  have can : canonical (comparePC base) = true := by
    simpa [offset] using (e.compareSeparate 0 (by decide)).2
  have sp : z357.regs.rsp-8 = spillAddress s 44 := by
    change t.regs.rsp-8 = _
    rw [h.sp,BitVec.sub_sub];rfl
  let out := {z357 with regs := {z357.regs with rsp := spillAddress s 44}, rip := comparePC base, mem := z357.mem.writeSize .q (spillAddress s 44) (base+362)}
  have target : z357.rip+5#64+(-2234) = comparePC base := by
    rw [ret,BitVec.add_assoc,comparePC,BitVec.sub_eq_add_neg];rfl
  have exec : step ⟨.call (.rel (-2234)),5⟩ z357 = out := by
    rw [call_effect z357 _ h.live (by rw [target];exact can),target,ret]
    simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
    rw [show z357.regs.rsp-BitVec.ofNat 64 Size.q.bytes = spillAddress s 44 from sp]
    rfl
  have jump := one (s:=z357) (off:=357) (vals.stable.code e) (by decide +kernel) pc357 h.live (dec357 win) exec
  unfold observe at jump
  rw [pc357,sp] at jump
  refine ⟨out,p333.trans (p341.trans (p349.trans jump)),rfl,h.live,h.df,rfl,
    h.left,?_,h.right,?_,?_,read_write_word _ _ _,Counts.call e vals _⟩
  · change t.regs.rsp+256 = _
    rw [h.sp];rfl
  · change t.regs.rsp+264 = _
    rw [h.sp];rfl
  · change t.regs.rsp+272 = _
    rw [h.sp];rfl

theorem args (e : Entry win base s) (h : Prepared base s t) :
    ∃ u, Path base t (argsLog base s) u ∧ Args base s u := by
  obtain ⟨v,a,f⟩ := stageCounts e h
  obtain ⟨u,b,g⟩ := invokeCompare e f
  exact ⟨u,a.trans b,g⟩

end Quic.PeerIDOk.X86_64
