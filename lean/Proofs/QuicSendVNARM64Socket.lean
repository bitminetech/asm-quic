import Proofs.QuicSendVNARM64At
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

def socketLog (base sp : Address) (p : Pointers) (l : Layout) : List Event :=
  [⟨base+88,4,[(.read,sp+128,8)]⟩,⟨base+92,4,[(.read,p.scratch+8,8)]⟩,⟨base+96,4,[]⟩,
    ⟨base+100,4,[]⟩,⟨base+104,4,[(.read,p.event+16,8)]⟩,⟨base+108,4,[(.write,l.slot+16,8)]⟩]

theorem locate (e : Entry os base s) (h : At base s t 88)
    (amount : t.mem.read64 (stack s+128) = BitVec.ofNat 64 (data s).used) :
    ∃ v, Path base t [⟨base+88,4,[(.read,stack s+128,8)]⟩,
      ⟨base+92,4,[(.read,reg s 28+8,8)]⟩,⟨base+96,4,[]⟩,⟨base+100,4,[]⟩] v ∧
      At base s v 104 ∧ reg v 22 = (data s).slot := by
  have al := stackAlign e h.sp
  have rd : t.mem.canRead (t.sp+128) 8 = true := by
    rw [h.sp];exact h.ready.stable.stackRead e (i:=128) (by decide)
  have sc : t.mem.canRead (reg t 28+8) 8 = true := by
    rw [h.scratch]
    exact h.ready.stable.keep.readable _ _ (e.scratchRead 8 8 (by decide))
  let z22 := t
  have pc22 : z22.pc = base+88 := h.pc
  have code := h.ready.stable.code e
  have p22 := one (s:=z22) (k:=22) code (by decide) pc22 h.live dec22
    (op22_eq _ _ al rd)
  let z23 := op22 z22
  have pc23 : z23.pc = base+92 := by
    change z22.pc+4 = _
    rw [pc22,BitVec.add_assoc];rfl
  have p23 := one (s:=z23) (k:=23) code (by decide) pc23 h.live dec23
    (op23_eq _ _ sc)
  let z24 := op23 z23
  have pc24 : z24.pc = base+96 := by
    change z23.pc+4 = _
    rw [pc23,BitVec.add_assoc];rfl
  have p24 := one (s:=z24) (k:=24) code (by decide) pc24 h.live dec24
    (op24_eq _ _)
  let z25 := op24 z24
  have pc25 : z25.pc = base+100 := by
    change z24.pc+4 = _
    rw [pc24,BitVec.add_assoc];rfl
  have p25 := one (s:=z25) (k:=25) code (by decide) pc25 h.live dec25
    (op25_eq _ _)
  let z26 := op25 z25
  have pc26 : z26.pc = base+104 := by
    change z25.pc+4 = _
    rw [pc25,BitVec.add_assoc];rfl
  have path := p22.trans (p23.trans (p24.trans (p25)))
  change Path base t [⟨base+88,4,[(.read,t.sp+128,8)]⟩,
    ⟨base+92,4,[(.read,reg t 28+8,8)]⟩,⟨base+96,4,[]⟩,⟨base+100,4,[]⟩] z26 at path
  rw [h.sp,h.scratch] at path
  refine ⟨z26,path,⟨pc26,h.live,h.sp,h.header,h.size,h.event,h.scratch,h.node,h.ready⟩,?_⟩
  change t.mem.read64 (reg t 28+8) + t.mem.read64 (t.sp+128) = _
  rw [h.sp,amount,h.scratch,show reg s 28 = (pointers s).scratch by rfl,h.ready.stable.actions e]
  rfl

theorem saveSocket (e : Entry os base s) (h : At base s t 104) (ptr : reg t 22 = (data s).slot) :
    ∃ v, Path base t [⟨base+104,4,[(.read,reg s 23+16,8)]⟩,
      ⟨base+108,4,[(.write,(data s).slot+16,8)]⟩] v ∧ At base s v 112 ∧ reg v 22 = (data s).slot ∧
      v.mem.read64 ((data s).slot+16) = s.mem.read64 ((pointers s).event+16) := by
  have ev : t.mem.canRead (reg t 23+16) 8 = true := by
    rw [h.event]
    exact h.ready.stable.keep.readable _ _ (e.eventRead 16 8 (by decide))
  let z26 := t
  have pc26 : z26.pc = base+104 := h.pc
  have code := h.ready.stable.code e
  have p26 := one (s:=z26) (k:=26) code (by decide) pc26 h.live dec26
    (op26_eq _ _ ev)
  let z27 := op26 z26
  have pc27 : z27.pc = base+108 := by
    change z26.pc+4 = _
    rw [pc26,BitVec.add_assoc];rfl
  have permit : t.mem.canWrite (reg t 22+16) 8 = true := by
    rw [ptr];exact h.ready.permit e (i:=16) (by have := h.ready.slot.low;omega)
  have p27 := one (s:=z27) (k:=27) code (by decide) pc27 h.live dec27
    (op27_eq _ _ permit)
  let z28 := op27 z27
  have pc28 : z28.pc = base+112 := by
    change z27.pc+4 = _
    rw [pc27,BitVec.add_assoc];rfl
  have path := p26.trans (p27)
  have val : reg z27 9 = s.mem.read64 ((pointers s).event+16) := by
    change t.mem.read64 (reg t 23+16) = _
    rw [h.event];exact h.ready.stable.socket e
  have stored : z28.mem = t.mem.write64 (offset (data s).slot 16)
      (s.mem.read64 ((pointers s).event+16)) := by
    change t.mem.write64 (reg t 22+16) (reg z27 9) = _
    rw [val,ptr];rfl
  change Path base t [⟨base+104,4,[(.read,reg t 23+16,8)]⟩,
    ⟨base+108,4,[(.write,reg t 22+16,8)]⟩] z28 at path
  rw [h.event,ptr] at path
  refine ⟨z28,path,⟨pc28,h.live,h.sp,h.header,h.size,h.event,h.scratch,h.node,?_⟩,ptr,?_⟩
  · rw [stored]
    exact h.ready.write e (by decide) (by unfold Layout.bodyEnd;omega) _
  · rw [stored]
    exact word_roundtrip _ _ _

theorem socket (e : Entry os base s) (h : At base s t 88)
    (amount : t.mem.read64 (stack s+128) = BitVec.ofNat 64 (data s).used) :
    ∃ v, Path base t (socketLog base (stack s) (pointers s) (data s)) v ∧
      At base s v 112 ∧ reg v 22 = (data s).slot ∧
      v.mem.read64 ((data s).slot+16) = s.mem.read64 ((pointers s).event+16) := by
  obtain ⟨u,a,b,c⟩ := locate e h amount
  obtain ⟨v,d,f⟩ := saveSocket e b c
  exact ⟨v,a.trans d,f⟩

end Quic.SendVN.ARM64
