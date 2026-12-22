import Proofs.QuicHkdfExtractRISCV64Select
noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Crypto.HKDFSHA256.RISCV64 (extract)

structure Entered (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (routinePC base extract)
  frame : Frame s t (writes p s)
  held : Held p s t
  ra : HasWord t 1 (offset base 270)
  key : HasWord t 10 (slot s 14)
  msg : HasWord t 11 (slot s 21)
  buf : HasWord t 12 (slot s 28)
  mac : HasWord t 13 (pointers s).dst
  headers : Headers p s t
  first : Payload p s t (pointers s).salt 136
  second : Payload p s t (pointers s).ikm 192
  capacity : rd p t (slot s 28) = 160

def launchLog (base : Address) (s : RAMMachine) :=
  [quiet base 252,
    touch base 256 true (slot s 28) 8,
    quiet base 258,
    quiet base 260,
    quiet base 262,
    quiet base 264,
    quiet base 266]

theorem launch (e : Entry p base s perm) (a252 : At p base s t 252)
    (h252 : Held p s t) (hd : Headers p s t)
    (l : Payload p s t (pointers s).salt 136) (r : Payload p s t (pointers s).ikm 192) :
    ∃ u, Path base t (launchLog base s) u ∧ Entered p base s u := by
  obtain ⟨p252,a256⟩ := a252.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 160 site252
  rw [show (0 : Address) + sign_extend (m:=64) (160 : BitVec 12) = 160 from BitVec.zero_add _] at p252 a256
  have h256 := heldSet a256 h252 (by decide)
  obtain ⟨p256,a258⟩ := a256.store8 e h256.sp (written a256 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 5 (by decide))) 224 site256
    (show stack s + sign_extend (m:=64) (224 : BitVec 12) = slot s 28 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs256 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 256) 256 u = touch base 256 true (slot s 28) 8 := by
    rw [show slot s 28 = reg u .x2+224 by rw [reg2 sp];rfl];rfl
  rw [obs256 _ h256.sp] at p256
  have h258 := heldSlot a258 h256 e (by decide) (by decide)
  obtain ⟨p258,a260⟩ := a258.addi e h258.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 112 site258
  rw [show stack s + sign_extend (m:=64) (112 : BitVec 12) = slot s 14 from rfl] at p258 a260
  have h260 := heldSet a260 h258 (by decide)
  obtain ⟨p260,a262⟩ := a260.addi e h260.sp (.inr (valid 2 (by decide))) 11 (valid 11 (by decide)) 168 site260
  rw [show stack s + sign_extend (m:=64) (168 : BitVec 12) = slot s 21 from rfl] at p260 a262
  have h262 := heldSet a262 h260 (by decide)
  obtain ⟨p262,a264⟩ := a262.addi e h262.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) 224 site262
  rw [show stack s + sign_extend (m:=64) (224 : BitVec 12) = slot s 28 from rfl] at p262 a264
  have h264 := heldSet a264 h262 (by decide)
  obtain ⟨p264,a266⟩ := a264.addReg e (zero _) h264.dst (.inl rfl)
    (.inr (valid 19 (by decide))) 13 (valid 13 (by decide)) site264
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p264 a266
  have h266 := heldSet a266 h264 (by decide)
  have loc : extract ∈ bodies := by simp [bodies]
  obtain ⟨p266,pc,ra,frame⟩ := a266.call e 48806 site266
    (by rw [routinePC,hmacPC,offset,offset,BitVec.add_assoc,BitVec.add_assoc];rfl)
    (e.routines extract loc).1
  have d := slotDelta e (by decide) a258
  have hd' := hd.keep e d (by decide) (by decide) (by decide)
  refine ⟨_,p252.trans (p256.trans (p258.trans (p260.trans (p262.trans (p264.trans p266))))),pc,frame,h266.call,ra,
    (carried a266 (carried a264 (carried a262 (written a260 (by decide)) (by decide)) (by decide)) (by decide)).call (by decide),
    (carried a266 (carried a264 (written a262 (by decide)) (by decide)) (by decide)).call (by decide),
    (carried a266 (written a264 (by decide)) (by decide)).call (by decide),
    (written a266 (by decide)).call (by decide),
    ?_,?_,?_,?_⟩
  · change Headers p s (called _ _ _)
    constructor <;> unfold rd <;> rw [readCall,readSet,readSet,readSet,readSet]
    · exact hd'.salt
    · exact hd'.ikm
  · unfold Payload
    rw [readCall,readSet,readSet,readSet,readSet]
    exact Filled.keep l (d.payload (k:=136) (floor e) (by decide) (by decide) (by decide))
  · unfold Payload
    rw [readCall,readSet,readSet,readSet,readSet]
    exact Filled.keep r (d.payload (k:=192) (floor e) (by decide) (by decide) (by decide))
  · unfold rd
    rw [readCall,readSet,readSet,readSet,readSet]
    exact slotValue e (by decide) a258

end Quic.HkdfExtract.RISCV64
