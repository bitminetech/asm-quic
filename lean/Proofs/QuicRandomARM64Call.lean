import Proofs.QuicRandomARM64Inputs
import Proofs.QuicRandomARM64Hash
namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}



open Quic.MessageHash.ARM64 (writable)
open Quic.TPWrite.ARM64.Access (store64)
variable {z : State} {m : Memory} {i j off n : Nat}

theorem counterOutside (e : Entry base delta s) (hp : other s p) (x : Address) :
    (m.write64 (counter s) x).cells p = m.cells p := by
  apply write64_outside
  intro j hj eq
  have bound := e.keyEnd
  have num := counterNat e
  have addr : (counter s + BitVec.ofNat 64 j).toNat = (counter s).toNat+j :=
    offsetNat _ _ (by omega)
  unfold other at hp
  rw [eq,addr] at hp;omega

structure Advanced (s z : State) (m : Memory) : Prop where
  stable : Stable s m
  same : ∀ p, ¬away s p → m.cells p = z.mem.cells p
  count : m.read64 (counter s) = z.mem.read64 (counter s)+1

structure Ready (s z : State) (m : Memory) : Prop extends Advanced s z m where
  packed : Packed z.mem.read64 m.read64 (key s) (buf s)

theorem advance (e : Entry base delta s) (h : At s z t base 23 8) :
    Ready s z (t.mem.write64 (counter s) (z.mem.read64 (counter s)+1)) := by
  refine ⟨⟨⟨store64 h.data.rights,?_⟩,?_,word_roundtrip _ _ _⟩,?_⟩
  · intro p hp hc hd
    rw [counterOutside e hc,(h.data.stable e h.prev).frame _ hp hc hd]
  · intro p hp
    have freeP := e.dstFree p (by unfold away at hp;unfold Native.inside;omega)
    have sep : other s p := by
      apply Classical.byContradiction
      intro bad
      unfold other at bad
      have := counterNat e
      exact hp (e.keyFree p (by unfold Native.inside;omega)).2
    rw [counterOutside e sep,h.data.outside e (.inl freeP)]
  · intro i hi
    refine Eq.trans ?_ (h.data.words i hi)
    apply read64_agrees
    intro j hj
    apply counterOutside e
    apply (stackSep e _).1
    rw [show offset (buf s) (8*i) + BitVec.ofNat 64 j = offset (buf s) (8*i+j) from plus _ _ _]
    have := e.room
    unfold free
    rw [offsetNat _ _ (by rw [bufNat e];omega),bufNat e];omega

structure Entered (s z t : State) (base delta : Address) : Prop where
  pc : t.pc = shaPC base delta
  live : t.status = .Running
  sp : t.sp = buf s
  lr : t.readReg64 .lr = base+112
  arg : t.readReg64 .x0 = buf s
  dst : t.readReg64 .x1 = digestPtr s
  keyEq : key t = key s
  cursor : reg t 20 = reg z 20
  remaining : reg t 21 = reg z 21
  data : Ready s z t.mem

theorem Entered.size (h : Entered s z t base delta) : (message t).bytes.size = 40 := by
  rw [count,h.arg,h.data.packed.headers.2.2];rfl

def callLog (base : Address) (s : State) : List Event :=
  [⟨base+92,4,[]⟩,⟨base+96,4,[(.write,counter s,8)]⟩,⟨base+100,4,[]⟩,⟨base+104,4,[]⟩,⟨base+108,4,[]⟩]

theorem call (e : Entry base delta s) (h : At s z t base 23 8) (read : reg t 9 = z.mem.read64 (counter s)) :
    ∃ u, Path base delta t (callLog base s) u ∧ Entered s z u base delta := by
  have p := h.run e (by decide) (dec23 e) (op23_eq _ _)
  let a := op23 t
  have g : At s z a base 24 8 := ⟨h.next,h.live,h.sp,h.keyEq,h.cursor,h.remaining,h.prev,h.data⟩
  have addr := ctrAddr g.keyEq
  have q := g.run e (by decide) (dec24 e) (op24_eq _ _ (by rw [addr,writable g.data.rights];exact e.ctrW))
  simp only [observe,counter,g.keyEq] at q
  let b := op24 a
  have data : Ready s z b.mem := by
    change Ready s z (t.mem.write64 (reg a 27+256) (reg t 9+1))
    rw [addr,read]
    exact advance e h
  have code := data.stable.code e
  have pcB : b.pc = base+100 := g.next
  have r := one (s:=b) (k:=25) code (by decide) pcB h.live (dec25 e) (op25_eq _ _)
  let c := op25 b
  have pcC : c.pc = base+104 := by change b.pc+4 = _;rw [pcB,BitVec.add_assoc];rfl
  have w := one (s:=c) (k:=26) code (by decide) pcC h.live (dec26 e) (op26_eq _ _)
  let d := op26 c
  have pcD : d.pc = base+108 := by change c.pc+4 = _;rw [pcC,BitVec.add_assoc];rfl
  have y := one (s:=d) (k:=27) code (by decide) pcD h.live (dec27 e) (op27_eq _ _)
  refine ⟨_,p.trans (q.trans (r.trans (w.trans y))),?_,h.live,h.sp,?_,h.sp,?_,
    h.keyEq,h.cursor,h.remaining,data⟩
  · change d.pc+delta = _
    rw [pcD];rfl
  · change d.pc+4 = _
    rw [pcD,BitVec.add_assoc];rfl
  · exact congrArg (· + 64) h.sp

theorem enter (e : Entry base delta s) (h : Head base s off n z) (pos : 0 < n) :
    ∃ t, Path base delta z (inputLog base s ++ callLog base s) t ∧ Entered s z t base delta := by
  obtain ⟨_,p,g,read⟩ := inputs e h pos
  obtain ⟨_,q,k⟩ := call e g read
  exact ⟨_,p.trans q,k⟩

#print axioms enter
end Quic.Random.ARM64
