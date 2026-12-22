import Proofs.QuicSendVNX86Route
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

structure Drawing (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = randomPC base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spillAddress s 18
  header : t.regs.rbp = s.regs.rdi
  event : t.regs.r12 = s.regs.rsi
  size : t.regs.r13 = BitVec.ofNat 64 (packetSize (data s).d (data s).s)
  scratch : t.regs.r14 = s.regs.r14
  node : t.regs.r15 = s.regs.r15
  ready : Ready s t.mem
  dst : t.regs.rdi = (data s).slot+64
  count : t.regs.rsi = 1
  ret : t.mem.readSize .q (spillAddress s 18) = base+201
  packet : t.mem.readSize .q (spillAddress s 16) = (data s).slot+64
  prefixData : Prefix (data s) (pointers s) s.mem.read t.mem.read

def drawLog (base sp a : Val) : List Event :=
  [⟨base+174,4,[(.read,sp,8)]⟩,⟨base+178,4,[(.write,a+56,8)]⟩,
    ⟨base+182,4,[]⟩,⟨base+186,5,[(.write,sp+8,8)]⟩,
    ⟨base+191,5,[]⟩,⟨base+196,5,[(.write,sp-8,8)]⟩]

theorem changedWord (m : Mem) (a v : Val) (sf : Val → Prop) (lim : a.toNat+8 ≤ 2^64) :
    Changed sf a 8 m.read (m.writeSize .q a v).read := by
  intro b _ sep
  apply writeN_outside
  intro j hj eq
  change j < 8 at hj
  have ha := congrArg BitVec.toNat eq
  rw [offset_nat _ _ (by omega)] at ha
  unfold Outside at sep
  omega

theorem draw (e : Entry os base s) (h : At base s t 174)
    (ptr : t.mem.readSize .q (spillAddress s 17) = (data s).slot)
    (bytes : Routed (data s) (pointers s) s.mem.read t.mem.read) :
    ∃ u, Path base t (drawLog base (s.regs.rsp-136) (data s).slot) u ∧ Drawing base s u := by
  have low := h.ready.slot.low
  let z174 := t
  have pc174 : z174.rip = base+174 := h.pc
  have code := h.ready.stable.code e
  have p174 := single174 (s:=z174) code pc174 h.live
  let z178 := op174 z174
  have pc178 : z178.rip = base+178 := by
    change z174.rip+4 = _
    rw [pc174,BitVec.add_assoc];rfl
  have slot : z178.regs.rax = (data s).slot := by
    change t.mem.readSize .q t.regs.rsp = _
    rw [h.sp];exact ptr
  have p178 := single178 (s:=z178) code pc178 h.live
  let z182 := op178 z178
  have pc182 : z182.rip = base+182 := by
    change z178.rip+4 = _
    rw [pc178,BitVec.add_assoc];rfl
  have stored : z182.mem = t.mem.writeSize .q (offset (data s).slot 56)
      (BitVec.ofNat 64 (packetSize (data s).d (data s).s)) := by
    change t.mem.writeSize .q (z178.regs.rax+56) t.regs.r13 = _
    rw [slot,h.size];rfl
  have ready : Ready s z182.mem := by
    rw [stored];exact h.ready.write e (by decide) (by unfold Layout.bodyEnd;omega) _
  have next := ready.stable.code e
  have p182 := single182 (s:=z182) next pc182 h.live
  let z186 := op182 z182
  have pc186 : z186.rip = base+186 := by
    change z182.rip+4 = _
    rw [pc182,BitVec.add_assoc];rfl
  have p186 := single186 (s:=z186) next pc186 h.live
  let z191 := op186 z186
  have pc191 : z191.rip = base+191 := by
    change z186.rip+5 = _
    rw [pc186,BitVec.add_assoc];rfl
  have dst : z186.regs.rdi = (data s).slot+64 := congrArg (· + 64) slot
  have saved : z191.mem = z182.mem.writeSize .q (spillAddress s 16) ((data s).slot+64) := by
    change z182.mem.writeSize .q (t.regs.rsp+8) z186.regs.rdi = _
    rw [dst,h.sp,show s.regs.rsp-136+8 = spillAddress s 16 by unfold spillAddress;bv_omega]
  have r : Ready s z191.mem := by
    rw [saved];exact ready.spill e (by decide) (by decide) _
  have p191 := single191 (s:=z191) (r.stable.code e) pc191 h.live
  let z196 := op191 z191
  have pc196 : z196.rip = base+196 := by
    change z191.rip+5 = _
    rw [pc191,BitVec.add_assoc];rfl
  have path := p174.trans (p178.trans (p182.trans (p186.trans (p191))))
  have ret : z196.rip+5#64 = base+201 := by rw [pc196,BitVec.add_assoc];rfl
  have can : canonical (randomPC base) = true := by
    simpa [offset] using (e.randomSeparate 0 (by decide)).2
  have st : z196.regs.rsp-8 = spillAddress s 18 := by
    change t.regs.rsp-8 = _
    rw [h.sp,BitVec.sub_sub];rfl
  let out := {z196 with regs := {z196.regs with rsp := spillAddress s 18}, rip := randomPC base, mem := z196.mem.writeSize .q (spillAddress s 18) (base+201)}
  have target : z196.rip+5#64+(-54697) = randomPC base := by
    rw [ret,BitVec.add_assoc,randomPC,BitVec.sub_eq_add_neg];rfl
  have exec : step ⟨.call (.rel (-54697)),5⟩ z196 = out := by
    rw [call_effect z196 _ h.live (by rw [target];exact can),target,ret]
    simp only [Cpu.push,Cpu.setRip,Cpu.writeMem,Cpu.setReg,Regs.set,Regs.get]
    rw [show z196.regs.rsp-BitVec.ofNat 64 Size.q.bytes = spillAddress s 18 from st]
    rfl
  have jump := one (s:=z196) (off:=196) (r.stable.code e) (by decide +kernel) pc196 h.live dec196 exec
  unfold observe at jump
  rw [pc196] at jump
  have trace : Path base t (drawLog base (s.regs.rsp-136) (data s).slot) out := by
    rw [← h.sp,← slot];exact path.trans jump
  have m3 : out.mem = z191.mem.writeSize .q (spillAddress s 18) (base+201) := rfl
  refine ⟨out,trace,⟨rfl,h.live,h.df,rfl,h.bp,h.event,h.size,h.scratch,h.node,r.spill e (by decide) (by decide) _,
    dst,rfl,read_write_word _ _ _,?_,?_⟩⟩
  · rw [m3,read_other_word e _ _ (by decide) (by decide) (by decide),saved,read_write_word]
  · have init : Prefix (data s) (pointers s) s.mem.read z182.mem.read := by
      rw [stored]
      have lim : (offset (data s).slot 56).toNat+8 ≤ 2^64 := by
        rw [h.ready.slot.atNat (by omega)];have := h.ready.slot.bytes.bound;omega
      refine ⟨(h.ready.slot.unchanged (i:=16) (j:=40) (k:=56) (n:=8) (by omega) (by omega)
        (.inl (by decide)) (changedWord _ _ _ _ lim)).trans bytes,?_⟩
      exact word_read (endian _) (read_write_word _ _ _)
    apply init.keep h.ready.slot
    intro a ha
    rw [m3,saved]
    exact (writeN_outside _ _ _ _ 8 (spillApart e (i:=18) (by decide) (by decide) (.inl ha))).trans
      (writeN_outside _ _ _ _ 8 (spillApart e (i:=16) (by decide) (by decide) (.inl ha)))

end Quic.SendVN.X86_64
