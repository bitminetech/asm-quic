import Proofs.QuicInitialDeriveARM64Frame
namespace Quic.InitialDerive.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {os : OS} {base a p : Address} {s t u : State}




theorem saveImage (e : Entry os base s) (n : Nat) (fit : n ≤ 6) :
    HasImage (win os) base (saves s n) := by
  apply keptImage e
  intro p h
  apply savedAway s n fit
  rintro i hi rfl
  exact slotBusy e hi h.1

theorem savedGrant (e : Entry os base s) (n : Nat) {j : Nat} (fit : j < 14) :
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
   ⟨base+28,4,[]⟩]

theorem firstPair (e : Entry os base s) :
    Path (win os) base s [⟨base,4,[(.write,stack s,16)]⟩,⟨base+4,4,[]⟩] (saving base s 1) := by
  have left : s.mem.canWrite (s.sp-112) 8 = true := by
    simpa [slotAddr,offset,stack] using e.writeStack 0 (by decide)
  have pc : s.pc = offset base (4*0) := by simp [offset,e.pc]
  have h := one (k:=0) e.code (by decide) pc e.live (dec0 (win os))
    (op0_eq _ s e.aligned left (e.writeStack 1 (by decide)))
  have eq : (op0 s).mem = saves s 1 := by
    simp [op0,saves,slotAddr,stack,offset,reg,Quic.HeapFree.ARM64.reg]
    <;> rfl
  have code : HasImage (win os) base (op0 s).mem := by rw [eq];exact saveImage e 1 (by decide)
  have pc1 : (op0 s).pc = offset base (4*1) := congrArg (· + 4) e.pc
  have q := one (k:=1) (s:=op0 s) code (by decide) pc1 e.live (dec1 (win os)) (op1_eq _ _)
  have out : op1 (op0 s) = saving base s 1 := by
    unfold op1
    simp [op0,saving,saves,slotAddr,stack,offset,e.pc,reg,Quic.HeapFree.ARM64.reg,BitVec.add_assoc]
    <;> rfl
  rw [out] at q
  have step := h.trans q
  simpa only [observe,stack,offset,Nat.mul_zero,BitVec.add_zero,BitVec.sub_eq_add_neg] using step

theorem save2 (e : Entry os base s) :
    Path (win os) base (saving base s 1) [⟨base+8,4,[(.write,stack s+16,16)]⟩] (saving base s 2) := by
  let v := saving base s 1
  have al : v.spAligned = true := stackAlign e rfl
  have g : v.mem.canWrite (v.sp+16+8) 8 = true := by
    rw [BitVec.add_assoc]
    exact savedGrant e 1 (j:=3) (by decide)
  have step := one (k:=2) (s:=v) (saveImage e 1 (by decide)) (by decide) rfl e.live (dec2 (win os))
    (op2_eq _ v al (savedGrant e 1 (j:=2) (by decide)) g)
  have out : op2 v = saving base s 2 := by
    simp only [op2,v,saving,offset,BitVec.add_assoc]
    rfl
  rw [out] at step
  exact step

theorem save3 (e : Entry os base s) :
    Path (win os) base (saving base s 2) [⟨base+12,4,[(.write,stack s+32,16)]⟩] (saving base s 3) := by
  let v := saving base s 2
  have al : v.spAligned = true := stackAlign e rfl
  have g : v.mem.canWrite (v.sp+32+8) 8 = true := by
    rw [BitVec.add_assoc]
    exact savedGrant e 2 (j:=5) (by decide)
  have step := one (k:=3) (s:=v) (saveImage e 2 (by decide)) (by decide) rfl e.live (dec3 (win os))
    (op3_eq _ v al (savedGrant e 2 (j:=4) (by decide)) g)
  have out : op3 v = saving base s 3 := by
    simp only [op3,v,saving,offset,BitVec.add_assoc]
    rfl
  rw [out] at step
  exact step

theorem save4 (e : Entry os base s) :
    Path (win os) base (saving base s 3) [⟨base+16,4,[(.write,stack s+48,16)]⟩] (saving base s 4) := by
  let v := saving base s 3
  have al : v.spAligned = true := stackAlign e rfl
  have g : v.mem.canWrite (v.sp+48+8) 8 = true := by
    rw [BitVec.add_assoc]
    exact savedGrant e 3 (j:=7) (by decide)
  have step := one (k:=4) (s:=v) (saveImage e 3 (by decide)) (by decide) rfl e.live (dec4 (win os))
    (op4_eq _ v al (savedGrant e 3 (j:=6) (by decide)) g)
  have out : op4 v = saving base s 4 := by
    simp only [op4,v,saving,offset,BitVec.add_assoc]
    rfl
  rw [out] at step
  exact step

theorem save5 (e : Entry os base s) :
    Path (win os) base (saving base s 4) [⟨base+20,4,[(.write,stack s+64,16)]⟩] (saving base s 5) := by
  let v := saving base s 4
  have al : v.spAligned = true := stackAlign e rfl
  have g : v.mem.canWrite (v.sp+64+8) 8 = true := by
    rw [BitVec.add_assoc]
    exact savedGrant e 4 (j:=9) (by decide)
  have step := one (k:=5) (s:=v) (saveImage e 4 (by decide)) (by decide) rfl e.live (dec5 (win os))
    (op5_eq _ v al (savedGrant e 4 (j:=8) (by decide)) g)
  have out : op5 v = saving base s 5 := by
    simp only [op5,v,saving,offset,BitVec.add_assoc]
    rfl
  rw [out] at step
  exact step

theorem save6 (e : Entry os base s) :
    Path (win os) base (saving base s 5) [⟨base+24,4,[(.write,stack s+80,16)]⟩] (saving base s 6) := by
  let v := saving base s 5
  have al : v.spAligned = true := stackAlign e rfl
  have g : v.mem.canWrite (v.sp+80+8) 8 = true := by
    rw [BitVec.add_assoc]
    exact savedGrant e 5 (j:=11) (by decide)
  have step := one (k:=6) (s:=v) (saveImage e 5 (by decide)) (by decide) rfl e.live (dec6 (win os))
    (op6_eq _ v al (savedGrant e 5 (j:=10) (by decide)) g)
  have out : op6 v = saving base s 6 := by
    simp only [op6,v,saving,offset,BitVec.add_assoc]
    rfl
  rw [out] at step
  exact step


def start (base : Address) (s : State) := op7 (saving base s 6)

theorem prefixPath (e : Entry os base s) :
    Path (win os) base s (prefixLog base s.sp) (start base s) := by
  let v := saving base s 6
  have code := saveImage e 6 (by decide)
  have alloc := one (s:=v) (k:=7) code (by decide) rfl e.live (dec7 (win os)) (op7_eq _ _)
  exact (firstPair e).trans ((save2 e).trans ((save3 e).trans ((save4 e).trans
    ((save5 e).trans ((save6 e).trans alloc)))))

end Quic.InitialDerive.ARM64
