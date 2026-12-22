import Proofs.QuicSendVNX86Ready
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

structure At (base : Val) (s t : Cpu) (off : Nat) (before : View := s.mem.read) : Prop where
  pc : t.rip = offset base off
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-136
  bp : t.regs.rbp = s.regs.rdi
  event : t.regs.r12 = s.regs.rsi
  size : t.regs.r13 = BitVec.ofNat 64 (packetSize (data s).d (data s).s)
  scratch : t.regs.r14 = s.regs.r14
  node : t.regs.r15 = s.regs.r15
  ready : Ready s t.mem before

theorem spillApart (e : Entry os base s) (lo : 7 ≤ i) (hi : i ≤ 18)
    (ha : stackFree s a ∨ s.regs.rsp.toNat-48 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat+8) :
    ∀ j < 8, a ≠ spillAddress s i + BitVec.ofNat 64 j := by
  intro j hj eq
  have := congrArg BitVec.toNat eq
  rw [slotByte e hi hj] at this
  have := e.stackLower
  unfold stackFree Quic.TlsHash.X86_64.outside at ha
  omega

theorem Ready.spill {before : View} (h : Ready s m before) (e : Entry os base s) (lo : 7 ≤ i) (hi : i ≤ 18) (v : Val) :
    Ready s (m.writeSize .q (spillAddress s i) v) before := by
  refine ⟨?_,h.slot,h.reserved.keep h.slot ?_⟩
  · intro a ha
    exact (writeN_outside m _ _ v 8 (spillApart e lo hi (ha.imp_left (fun g => g.1)))).trans (h.stable _ ha)
  · intro a ha
    exact writeN_outside m _ _ v 8 (spillApart e lo hi (.inl ha))

theorem Ready.spillRead {before : View} (h : Ready s m before) (e : Entry os base s) (small : i ≤ 18)
    (fit : j+8 ≤ (data s).size) (v : Val) :
    (m.writeSize .q (offset (data s).slot j) v).readSize .q (spillAddress s i) =
      m.readSize .q (spillAddress s i) := by
  apply read_word_unchanged
  intro k hk
  apply writeN_outside
  intro q hq
  change q < 8 at hq
  rw [show offset (data s).slot j + BitVec.ofNat 64 q = offset (data s).slot (j+q) from plus _ _ _]
  have sep := (h.slot.bytes.get (j+q) (by omega)).1
  intro eq
  rw [← eq] at sep
  unfold stackFree Quic.TlsHash.X86_64.outside at sep
  rw [slotByte e small hk] at sep
  have := e.stackLower;omega

def checkLog (base : Val) : List Event := [⟨base+74,3,[]⟩,⟨base+77,6,[]⟩]

theorem proceed (e : Entry os base s) (h : Prepared base s t) (r : Returned base s u)
    (done : Quic.Action.Registered.Completed (keyAt base s) 1 t.mem.read u.mem.read)
    (fit : (keyAt base s).fits) :
    ∃ v, Path base u (checkLog base) v ∧ At base s v 83 ∧
      v.mem.readSize .q (spillAddress s 9) = BitVec.ofNat 64 (data s).used := by
  obtain ⟨rd,amount⟩ := ready e h r done fit
  have ok : (keyAt base s).commit 1 = some ⟨(data s).count+(data s).size,(data s).used,⟨1,(data s).size⟩⟩ :=
    Quic.Action.append_eq_some fit
  have status : u.regs.rax = 0 := by rw [r.status,ok];rfl
  have code := r.stable.code e
  have p := single74 (s:=u) code r.pc r.live
  let w := op74 u
  have pc : w.rip = base+77 := by change u.rip+3 = _;rw [r.pc,BitVec.add_assoc];rfl
  have flag : Cc.ne.eval w.flags = false := by
    change Cc.ne.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = false
    rw [status];rfl
  have q := single77No (s:=w) code pc r.live flag
  refine ⟨op77No w,p.trans q,⟨?_,r.live,r.df,r.sp,r.bp,r.event,r.size,r.scratch,r.node,rd⟩,amount⟩
  change w.rip+6 = _
  rw [pc,BitVec.add_assoc];rfl

end Quic.SendVN.X86_64
