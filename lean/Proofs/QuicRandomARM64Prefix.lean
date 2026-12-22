import Proofs.QuicRandomARM64Frame
namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}



open Quic.MessageHash.ARM64 (op0 op0_eq op1 op1_eq op2 op2_eq op3 op3_eq op4 op4_eq op5 op5_eq op6 op6_eq)

theorem saveImage (e : Entry base delta s) (n : Nat) (fit : n ≤ 6) :
    HasImage base delta (saves s n) := by
  apply keptImage e
  intro p h
  apply savedAway s n fit
  rintro i hi rfl
  exact slotBusy e hi h.1

theorem savedGrant (e : Entry base delta s) (n : Nat) {j : Nat} (fit : j < 14) :
    (saves s n).canWrite (offset (stack s) (8*j)) 8 = true := by
  induction n with
  | zero => exact e.writeStack j fit
  | succ n ih => rw [saves,write64_canWrite,write64_canWrite,ih]

def saving (base : Address) (s : State) (n : Nat) : State :=
  {s with sp := stack s, regs := s.regs.write 29 (stack s), mem := saves s n, pc := offset base (4*(n+1))}

def prefixLog (base sp : Address) : List Event :=
  [⟨base,4,[(.write,sp-112,16)]⟩,⟨base+4,4,[]⟩,
   ⟨base+8,4,[(.write,sp-112+16,16)]⟩,
   ⟨base+12,4,[(.write,sp-112+32,16)]⟩,
   ⟨base+16,4,[(.write,sp-112+48,16)]⟩,
   ⟨base+20,4,[(.write,sp-112+64,16)]⟩,
   ⟨base+24,4,[(.write,sp-112+80,16)]⟩,
   ⟨base+28,4,[]⟩,⟨base+32,4,[]⟩,⟨base+36,4,[]⟩]

theorem firstPair (e : Entry base delta s) :
    Path base delta s [⟨base,4,[(.write,stack s,16)]⟩,⟨base+4,4,[]⟩] (saving base s 1) := by
  have left : s.mem.canWrite (s.sp-112) 8 = true := by
    simpa [slotAddr,offset,stack] using e.writeStack 0 (by decide)
  have pc : s.pc = offset base (4*0) := by simp [offset,e.pc]
  have h := one (k:=0) e.code (by decide) pc e.live (dec0 e)
    (op0_eq _ s e.aligned left (e.writeStack 1 (by decide)))
  have eq : (op0 s).mem = saves s 1 := by
    simp [op0,saves,slotAddr,stack,offset,reg,Quic.HeapFree.ARM64.reg]
    <;> rfl
  have code : HasImage base delta (op0 s).mem := by rw [eq];exact saveImage e 1 (by decide)
  have pc1 : (op0 s).pc = offset base (4*1) := congrArg (· + 4) e.pc
  have q := one (k:=1) (s:=op0 s) code (by decide) pc1 e.live (dec1 e) (op1_eq _ _)
  have out : op1 (op0 s) = saving base s 1 := by
    unfold op1
    simp [op0,saving,saves,slotAddr,stack,offset,e.pc,reg,Quic.HeapFree.ARM64.reg,BitVec.add_assoc]
    <;> rfl
  rw [out] at q
  have step := h.trans q
  simpa [observe,stack,offset] using step

theorem save2 (e : Entry base delta s) :
    Path base delta (saving base s 1) [⟨base+8,4,[(.write,stack s+16,16)]⟩] (saving base s 2) := by
  let v := saving base s 1
  have al : v.spAligned = true := stackAlign e rfl
  have g : v.mem.canWrite (v.sp+16+8) 8 = true := by
    rw [BitVec.add_assoc]
    exact savedGrant e 1 (j:=3) (by decide)
  have step := one (k:=2) (s:=v) (saveImage e 1 (by decide)) (by decide) rfl e.live (dec2 e)
    (op2_eq _ v al (savedGrant e 1 (j:=2) (by decide)) g)
  have out : op2 v = saving base s 2 := by
    simp only [op2,v,saving,offset,BitVec.add_assoc]
    rfl
  rw [out] at step
  exact step

theorem save3 (e : Entry base delta s) :
    Path base delta (saving base s 2) [⟨base+12,4,[(.write,stack s+32,16)]⟩] (saving base s 3) := by
  let v := saving base s 2
  have al : v.spAligned = true := stackAlign e rfl
  have g : v.mem.canWrite (v.sp+32+8) 8 = true := by
    rw [BitVec.add_assoc]
    exact savedGrant e 2 (j:=5) (by decide)
  have step := one (k:=3) (s:=v) (saveImage e 2 (by decide)) (by decide) rfl e.live (dec3 e)
    (op3_eq _ v al (savedGrant e 2 (j:=4) (by decide)) g)
  have out : op3 v = saving base s 3 := by
    simp only [op3,v,saving,offset,BitVec.add_assoc]
    rfl
  rw [out] at step
  exact step

theorem save4 (e : Entry base delta s) :
    Path base delta (saving base s 3) [⟨base+16,4,[(.write,stack s+48,16)]⟩] (saving base s 4) := by
  let v := saving base s 3
  have al : v.spAligned = true := stackAlign e rfl
  have g : v.mem.canWrite (v.sp+48+8) 8 = true := by
    rw [BitVec.add_assoc]
    exact savedGrant e 3 (j:=7) (by decide)
  have step := one (k:=4) (s:=v) (saveImage e 3 (by decide)) (by decide) rfl e.live (dec4 e)
    (op4_eq _ v al (savedGrant e 3 (j:=6) (by decide)) g)
  have out : op4 v = saving base s 4 := by
    simp only [op4,v,saving,offset,BitVec.add_assoc]
    rfl
  rw [out] at step
  exact step

theorem save5 (e : Entry base delta s) :
    Path base delta (saving base s 4) [⟨base+20,4,[(.write,stack s+64,16)]⟩] (saving base s 5) := by
  let v := saving base s 4
  have al : v.spAligned = true := stackAlign e rfl
  have g : v.mem.canWrite (v.sp+64+8) 8 = true := by
    rw [BitVec.add_assoc]
    exact savedGrant e 4 (j:=9) (by decide)
  have step := one (k:=5) (s:=v) (saveImage e 4 (by decide)) (by decide) rfl e.live (dec5 e)
    (op5_eq _ v al (savedGrant e 4 (j:=8) (by decide)) g)
  have out : op5 v = saving base s 5 := by
    simp only [op5,v,saving,offset,BitVec.add_assoc]
    rfl
  rw [out] at step
  exact step

theorem save6 (e : Entry base delta s) :
    Path base delta (saving base s 5) [⟨base+24,4,[(.write,stack s+80,16)]⟩] (saving base s 6) := by
  let v := saving base s 5
  have al : v.spAligned = true := stackAlign e rfl
  have g : v.mem.canWrite (v.sp+80+8) 8 = true := by
    rw [BitVec.add_assoc]
    exact savedGrant e 5 (j:=11) (by decide)
  have step := one (k:=6) (s:=v) (saveImage e 5 (by decide)) (by decide) rfl e.live (dec6 e)
    (op6_eq _ v al (savedGrant e 5 (j:=10) (by decide)) g)
  have out : op6 v = saving base s 6 := by
    simp only [op6,v,saving,offset,BitVec.add_assoc]
    rfl
  rw [out] at step
  exact step


def start (base : Address) (s : State) := op9 (op8 (op7 (saving base s 6)))

theorem prefixPath (e : Entry base delta s) :
    Path base delta s (prefixLog base s.sp) (start base s) := by
  let v := saving base s 6
  have code := saveImage e 6 (by decide)
  have alloc := one (s:=v) (k:=7) code (by decide) rfl e.live (dec7 e) (op7_eq _ _)
  have pc : (op7 v).pc = offset base (4*8) := by
    change base+28+4 = _
    rw [BitVec.add_assoc];rfl
  have arg := one (s:=op7 v) (k:=8) code (by decide) pc e.live (dec8 e) (op8_eq _ _)
  have pc' : (op8 (op7 v)).pc = offset base (4*9) := by
    change (op7 v).pc+4 = _
    rw [pc,offset,BitVec.add_assoc];rfl
  have cnt := one (s:=op8 (op7 v)) (k:=9) code (by decide) pc' e.live (dec9 e) (op9_eq _ _)
  exact (firstPair e).trans ((save2 e).trans ((save3 e).trans ((save4 e).trans
    ((save5 e).trans ((save6 e).trans (alloc.trans (arg.trans cnt)))))))

theorem startHead (e : Entry base delta s) : Head base s 0 (size s) (start base s) := by
  refine ⟨?_,e.live,?_,rfl,?_,?_,Nat.zero_add _,(prefixPath e).keeps,fun _ _ _ _ => rfl⟩
  · change base+28+4+4+4 = _
    simp only [BitVec.add_assoc];rfl
  · change s.sp-112-96 = _
    rw [BitVec.sub_sub];rfl
  · change dst s = _
    simp [offset]
  · change reg s 1 = _
    simp [size]

#print axioms startHead
end Quic.Random.ARM64
