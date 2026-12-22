import Proofs.QuicDeriveSecretARM64Frame
namespace Quic.DeriveSecret.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}


def saves (s : State) (n : Nat) := savedMemory s (stack s) n
def child (base : Address) (s : State) := {seed base s with mem := saves s 6}

theorem savedAway (s : State) (n : Nat) (fit : n ≤ 6) {a : Address}
    (sep : ∀ i < 96, a ≠ offset (stack s) i) : (saves s n).cells a = s.mem.cells a := by
  unfold saves
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [savedMemory,write64_outside,write64_outside]
    · exact ih (by omega)
    all_goals
      intro i hi
      unfold slot
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact sep _ (by omega)

theorem saveImage (e : Entry base delta s) (n : Nat) (fit : n ≤ 6) :
    HasImage base (saves s n) := by
  apply keptImage e
  intro p h _ _
  apply savedAway s n fit
  rintro i hi rfl
  exact slotBusy e hi h

theorem savedGrant (e : Entry base delta s) (n : Nat) {j : Nat} (fit : j < 12) :
    (saves s n).canWrite (offset (stack s) (8*j)) 8 = true := by
  unfold saves
  induction n with
  | zero => exact e.writeStack j fit
  | succ n ih => rw [savedMemory,write64_canWrite,write64_canWrite,ih]

def saving (base : Address) (s : State) (n : Nat) : State :=
  {s with sp := stack s, regs := s.regs.write 29 (stack s), mem := saves s n, pc := offset base (4*(n+1))}

def prefixLog (base sp : Address) : List Event :=
  [⟨base,4,[(.write,sp-96,16)]⟩,⟨base+4,4,[]⟩,
   ⟨base+8,4,[(.write,sp-96+16,16)]⟩,
   ⟨base+12,4,[(.write,sp-96+32,16)]⟩,
   ⟨base+16,4,[(.write,sp-96+48,16)]⟩,
   ⟨base+20,4,[(.write,sp-96+64,16)]⟩,
   ⟨base+24,4,[(.write,sp-96+80,16)]⟩,
   ⟨base+28,4,[]⟩,⟨base+32,4,[]⟩,⟨base+36,4,[]⟩,⟨base+40,4,[]⟩,
   ⟨base+44,4,[]⟩,⟨base+48,4,[]⟩]

theorem firstPair (e : Entry base delta s) :
    Path base s [⟨base,4,[(.write,stack s,16)]⟩,⟨base+4,4,[]⟩] (saving base s 1) := by
  have left : s.mem.canWrite (s.sp-96) 8 = true := by
    simpa [offset,stack] using e.writeStack 0 (by decide)
  have pc : s.pc = offset base (4*0) := by simp [offset,e.pc]
  have h := one (k:=0) e.code (by decide) pc e.live dec0
    (op0_eq _ s e.aligned left (e.writeStack 1 (by decide)))
  have eq : (op0 s).mem = saves s 1 := by
    simp [op0,saves,savedMemory,stack,slot,saveOrder,reg,Quic.HeapFree.ARM64.reg]
    <;> rfl
  have code : HasImage base (op0 s).mem := by rw [eq];exact saveImage e 1 (by decide)
  have pc1 : (op0 s).pc = offset base (4*1) := congrArg (· + 4) e.pc
  have q := one (k:=1) (s:=op0 s) code (by decide) pc1 e.live dec1 (op1_eq _ _)
  have out : op1 (op0 s) = saving base s 1 := by
    unfold op1
    simp [op0,saving,saves,savedMemory,stack,slot,saveOrder,e.pc,reg,Quic.HeapFree.ARM64.reg,offset,BitVec.add_assoc]
    <;> rfl
  rw [out] at q
  have step := h.trans q
  simpa [observe,stack] using step

theorem save2 (e : Entry base delta s) :
    Path base (saving base s 1) [⟨base+8,4,[(.write,stack s+16,16)]⟩] (saving base s 2) := by
  let v := saving base s 1
  have al : v.spAligned = true := e.hash.aligned
  have g : v.mem.canWrite (v.sp+16+8) 8 = true := by
    rw [BitVec.add_assoc]
    exact savedGrant e 1 (j:=3) (by decide)
  have step := one (k:=2) (s:=v) (saveImage e 1 (by decide)) (by decide) rfl e.live dec2
    (op2_eq _ v al (savedGrant e 1 (j:=2) (by decide)) g)
  have out : op2 v = saving base s 2 := by
    simp only [op2,v,saving,offset,BitVec.add_assoc]
    rfl
  rw [out] at step
  exact step

theorem save3 (e : Entry base delta s) :
    Path base (saving base s 2) [⟨base+12,4,[(.write,stack s+32,16)]⟩] (saving base s 3) := by
  let v := saving base s 2
  have al : v.spAligned = true := e.hash.aligned
  have g : v.mem.canWrite (v.sp+32+8) 8 = true := by
    rw [BitVec.add_assoc]
    exact savedGrant e 2 (j:=5) (by decide)
  have step := one (k:=3) (s:=v) (saveImage e 2 (by decide)) (by decide) rfl e.live dec3
    (op3_eq _ v al (savedGrant e 2 (j:=4) (by decide)) g)
  have out : op3 v = saving base s 3 := by
    simp only [op3,v,saving,offset,BitVec.add_assoc]
    rfl
  rw [out] at step
  exact step

theorem save4 (e : Entry base delta s) :
    Path base (saving base s 3) [⟨base+16,4,[(.write,stack s+48,16)]⟩] (saving base s 4) := by
  let v := saving base s 3
  have al : v.spAligned = true := e.hash.aligned
  have g : v.mem.canWrite (v.sp+48+8) 8 = true := by
    rw [BitVec.add_assoc]
    exact savedGrant e 3 (j:=7) (by decide)
  have step := one (k:=4) (s:=v) (saveImage e 3 (by decide)) (by decide) rfl e.live dec4
    (op4_eq _ v al (savedGrant e 3 (j:=6) (by decide)) g)
  have out : op4 v = saving base s 4 := by
    simp only [op4,v,saving,offset,BitVec.add_assoc]
    rfl
  rw [out] at step
  exact step

theorem save5 (e : Entry base delta s) :
    Path base (saving base s 4) [⟨base+20,4,[(.write,stack s+64,16)]⟩] (saving base s 5) := by
  let v := saving base s 4
  have al : v.spAligned = true := e.hash.aligned
  have g : v.mem.canWrite (v.sp+64+8) 8 = true := by
    rw [BitVec.add_assoc]
    exact savedGrant e 4 (j:=9) (by decide)
  have step := one (k:=5) (s:=v) (saveImage e 4 (by decide)) (by decide) rfl e.live dec5
    (op5_eq _ v al (savedGrant e 4 (j:=8) (by decide)) g)
  have out : op5 v = saving base s 5 := by
    simp only [op5,v,saving,offset,BitVec.add_assoc]
    rfl
  rw [out] at step
  exact step

theorem save6 (e : Entry base delta s) :
    Path base (saving base s 5) [⟨base+24,4,[(.write,stack s+80,16)]⟩] (saving base s 6) := by
  let v := saving base s 5
  have al : v.spAligned = true := e.hash.aligned
  have g : v.mem.canWrite (v.sp+80+8) 8 = true := by
    rw [BitVec.add_assoc]
    exact savedGrant e 5 (j:=11) (by decide)
  have step := one (k:=6) (s:=v) (saveImage e 5 (by decide)) (by decide) rfl e.live dec6
    (op6_eq _ v al (savedGrant e 5 (j:=10) (by decide)) g)
  have out : op6 v = saving base s 6 := by
    simp only [op6,v,saving,offset,BitVec.add_assoc]
    rfl
  rw [out] at step
  exact step

theorem prefixPath (e : Entry base delta s) :
    Path base s (prefixLog base s.sp) (child base s) := by
  let v := saving base s 6
  have code := saveImage e 6 (by decide)
  let v7 := v
  have pc7 : v7.pc = offset base (4*7) := rfl
  have p7 := one (s:=v7) (k:=7) code (by decide) pc7 e.live dec7 (op7_eq _ _)
  let v8 := op7 v7
  have pc8 : v8.pc = offset base (4*8) := by
    change v7.pc + 4 = _
    rw [pc7,offset,BitVec.add_assoc];rfl
  have p8 := one (s:=v8) (k:=8) code (by decide) pc8 e.live dec8 (op8_eq _ _)
  let v9 := op8 v8
  have pc9 : v9.pc = offset base (4*9) := by
    change v8.pc + 4 = _
    rw [pc8,offset,BitVec.add_assoc];rfl
  have p9 := one (s:=v9) (k:=9) code (by decide) pc9 e.live dec9 (op9_eq _ _)
  let v10 := op9 v9
  have pc10 : v10.pc = offset base (4*10) := by
    change v9.pc + 4 = _
    rw [pc9,offset,BitVec.add_assoc];rfl
  have p10 := one (s:=v10) (k:=10) code (by decide) pc10 e.live dec10 (op10_eq _ _)
  let v11 := op10 v10
  have pc11 : v11.pc = offset base (4*11) := by
    change v10.pc + 4 = _
    rw [pc10,offset,BitVec.add_assoc];rfl
  have p11 := one (s:=v11) (k:=11) code (by decide) pc11 e.live dec11 (op11_eq _ _)
  let v12 := op11 v11
  have pc12 : v12.pc = offset base (4*12) := by
    change v11.pc + 4 = _
    rw [pc11,offset,BitVec.add_assoc];rfl
  have p12 := one (s:=v12) (k:=12) code (by decide) pc12 e.live dec12 (op12_eq _ _)
  have out : op12 v12 = child base s := by
    unfold op12
    rw [pc12]
    change ({v12 with regs := v12.regs.write 30 (base+48+4), pc := base+48+(-560)} : State) = _
    rw [BitVec.add_assoc base 48 4]
    rfl
  rw [out] at p12
  exact (firstPair e).trans ((save2 e).trans ((save3 e).trans ((save4 e).trans
    ((save5 e).trans ((save6 e).trans (p7.trans (p8.trans (p9.trans (p10.trans (p11.trans p12))))))))))

#print axioms prefixPath
end Quic.DeriveSecret.ARM64
