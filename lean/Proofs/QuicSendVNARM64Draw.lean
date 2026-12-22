import Proofs.QuicSendVNARM64Route
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

structure Drawing (base : Address) (s t : State) : Prop where
  pc : t.pc = randomPC base
  live : t.status = .Running
  sp : t.sp = stack s
  header : reg t 20 = reg s 0
  slot : reg t 22 = (data s).slot
  packet : reg t 24 = (data s).slot+64
  size : reg t 21 = BitVec.ofNat 64 (packetSize (data s).d (data s).s)
  event : reg t 23 = reg s 23
  scratch : reg t 28 = reg s 28
  node : reg t 27 = reg s 27
  ready : Ready s t.mem
  dst : reg t 0 = (data s).slot+64
  count : reg t 1 = 1
  ret : reg t 30 = base+232
  prefixData : Prefix (data s) (pointers s) s.mem.read8 t.mem.read8

def drawLog (base a : Address) : List Event :=
  [⟨base+212,4,[(.write,a+56,8)]⟩,⟨base+216,4,[]⟩,⟨base+220,4,[]⟩,
    ⟨base+224,4,[]⟩,⟨base+228,4,[]⟩]

theorem changedWord (m : Memory) (a v : Address) (sf : Address → Prop) (lim : a.toNat + 8 ≤ 2^64) :
    Changed sf a 8 m.read8 (m.write64 a v).read8 := by
  intro b _ sep
  apply Quic.Action.ARM64.read8Other
  intro j hj eq
  have ha := congrArg BitVec.toNat eq
  rw [Quic.Action.Registered.addressNat (by omega)] at ha
  unfold Outside at sep
  omega

theorem draw (e : Entry os base s) (h : At base s t 212)
    (ptr : reg t 22 = (data s).slot)
    (bytes : Routed (data s) (pointers s) s.mem.read8 t.mem.read8) :
    ∃ u, Path base t (drawLog base (data s).slot) u ∧ Drawing base s u := by
  have low := h.ready.slot.low
  have grant : t.mem.canWrite (reg t 22+56) 8 = true := by
    rw [ptr];exact h.ready.permit e (i:=56) (by omega)
  let z53 := t
  have pc53 : z53.pc = base+212 := h.pc
  have code := h.ready.stable.code e
  have p53 := one (s:=z53) (k:=53) code (by decide) pc53 h.live dec53
    (op53_eq _ _ grant)
  let z54 := op53 z53
  have pc54 : z54.pc = base+216 := by
    change z53.pc+4 = _
    rw [pc53,BitVec.add_assoc];rfl
  have stored : z54.mem = t.mem.write64 (offset (data s).slot 56)
      (BitVec.ofNat 64 (packetSize (data s).d (data s).s)) := by
    change t.mem.write64 (reg t 22+56) (reg t 21) = _
    rw [ptr,h.size];rfl
  have ready : Ready s z54.mem := by
    rw [stored];exact h.ready.write e (by decide) (by unfold Layout.bodyEnd;omega) _
  have next := ready.stable.code e
  have p54 := one (s:=z54) (k:=54) next (by decide) pc54 h.live dec54
    (op54_eq _ _)
  let z55 := op54 z54
  have pc55 : z55.pc = base+220 := by
    change z54.pc+4 = _
    rw [pc54,BitVec.add_assoc];rfl
  have p55 := one (s:=z55) (k:=55) next (by decide) pc55 h.live dec55
    (op55_eq _ _)
  let z56 := op55 z55
  have pc56 : z56.pc = base+224 := by
    change z55.pc+4 = _
    rw [pc55,BitVec.add_assoc];rfl
  have p56 := one (s:=z56) (k:=56) next (by decide) pc56 h.live dec56
    (op56_eq _ _)
  let z57 := op56 z56
  have pc57 : z57.pc = base+228 := by
    change z56.pc+4 = _
    rw [pc56,BitVec.add_assoc];rfl
  have path := p53.trans (p54.trans (p55.trans (p56)))
  have jump := one (s:=z57) (k:=57) next (by decide) pc57 h.live dec57 (op57_eq _ _)
  have trace : Path base t (drawLog base (data s).slot) (op57 z57) := by
    rw [← ptr];exact path.trans jump
  have dest : reg z57 24 = (data s).slot+64 := congrArg (· + 64) ptr
  refine ⟨_,trace,⟨?_,h.live,h.sp,h.header,ptr,dest,h.size,h.event,h.scratch,h.node,ready,dest,rfl,?_,?_⟩⟩
  · change z57.pc+(-54212) = _
    rw [pc57,BitVec.add_assoc,randomPC,BitVec.sub_eq_add_neg];rfl
  · change z57.pc+4 = _
    rw [pc57,BitVec.add_assoc];rfl
  · change Prefix (data s) (pointers s) s.mem.read8 z54.mem.read8
    rw [stored]
    have lim : (offset (data s).slot 56).toNat+8 ≤ 2^64 := by
      rw [h.ready.slot.atNat (by omega)];have := h.ready.slot.bytes.bound;omega
    refine ⟨(h.ready.slot.unchanged (i:=16) (j:=40) (k:=56) (n:=8) (by omega) (by omega)
      (.inl (by decide)) (changedWord _ _ _ _ lim)).trans bytes,?_⟩
    exact word_read (endian _) (word_roundtrip _ _ _)

end Quic.SendVN.ARM64
