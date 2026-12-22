import Proofs.QuicFinMessageRISCV64Bytes

noncomputable section
namespace Quic.FinMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinMessage.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


theorem reg19 (h : HasWord t 19 v) : reg t .x19 = v := by
  change t.regs.get? .x19 = some v at h
  simp [reg,h]

theorem putHeader (e : Entry p base s perm) (pos : At p base s t off) (h : Held p s t i)
    (key : HasWord t 11 (secret s)) (val : HasWord t k v) (kr : ReadableReg k)
    (imm : BitVec 12) (site : Certified off 4 (.STORE (imm,rx k,rx 19,1)))
    (addr : dst s + sign_extend (m:=64) imm = offset (dst s) i) (hi : i < 4)
    (eq : header[i]? = some (UInt8.ofBitVec (v.setWidth 8)))
    (obs : observe (offset base off) off t = touch base off true (offset (dst s) i) 1) :
    ∃ u, Path base t [touch base off true (offset (dst s) i) 1] u ∧
      At p base s u (off+4) ∧ Held p s u (i+1) ∧ HasWord u 11 (secret s) := by
  obtain ⟨path,next⟩ := pos.store1 e h.arg val (.inr (valid 19 (by decide))) kr imm site addr
    (grant p s hi) (Nat.mod_one _)
  rw [obs] at path
  exact ⟨_,path,next,h.putByte e hi eq,key.stored⟩

def front (base : Address) (s : RAMMachine) :=
  ([quiet base 0] ++ (List.range 13).map (spillEvent base (stack s))) ++
  [quiet base 28,quiet base 30,touch base 32 true (offset (dst s) 0) 1,
    touch base 36 true (offset (dst s) 1) 1,touch base 40 true (offset (dst s) 2) 1,
    quiet base 44,touch base 48 true (offset (dst s) 3) 1,
    quiet base 52,quiet base 54,quiet base 58]

structure Ready (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (macPC base)
  ra : t.regs.get? .x1 = some (offset base 62)
  held : Held p s t 4
  frame : Frame s t (writes p s)
  key : HasWord t 10 (secret s)
  output : HasWord t 11 (dst s+4)

theorem launch (e : Entry p base s perm) :
    ∃ t, Path base s (front base s) t ∧ Ready p base s t := by
  obtain ⟨a,run,h⟩ := pushAll (i:=13) e (by decide)
  obtain ⟨p28,b⟩ := h.pos.addReg e (zero _) h.arg (.inl rfl) (.inr (valid 10 (by decide)))
    19 (valid 19 (by decide)) site28
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p28 b
  have h30 : Held p s (set a (offset base 30) 19 (dst s)) 0 :=
    ⟨carried b h.sp (by decide),written b (by decide),carried b h.tlsPtr (by decide),
      initializedSet h.init,h.slots,fun _ hi => (Nat.not_lt_zero _ hi).elim,
      fun a ha _ => h.same e a (fun w => ha (narrow e w))⟩
  obtain ⟨p30,c⟩ := b.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 20 site30
  have h32 := heldSet c h30 (by decide)
  have k32 := carried c (carried b h.outPtr (by decide)) (by decide)
  obtain ⟨t36,p32,a36,h36,k36⟩ := putHeader e c h32 k32 (written c (by decide))
    (.inr (valid 5 (by decide))) 0 site32 rfl (by decide) rfl (by
      simp [observe,touch,offset]
      exact reg19 h32.arg)
  obtain ⟨t40,p36,a40,h40,k40⟩ := putHeader e a36 h36 k36 (zero _) (.inl rfl)
    1 site36 rfl (by decide) rfl (by
      simp [observe,touch,reg19 h36.arg,offset])
  obtain ⟨t44,p40,a44,h44,k44⟩ := putHeader e a40 h40 k40 (zero _) (.inl rfl)
    2 site40 rfl (by decide) rfl (by
      simp [observe,touch,reg19 h40.arg,offset])
  obtain ⟨p44,a48⟩ := a44.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 32 site44
  have h48 := heldSet a48 h44 (by decide)
  obtain ⟨t52,p48,a52,h52,k52⟩ := putHeader e a48 h48 (carried a48 k44 (by decide)) (written a48 (by decide))
    (.inr (valid 5 (by decide))) 3 site48 rfl (by decide) rfl (by
      simp [observe,touch,offset]
      exact reg19 h48.arg)
  obtain ⟨p52,a54⟩ := a52.addReg e (zero _) k52 (.inl rfl) (.inr (valid 11 (by decide)))
    10 (valid 10 (by decide)) site52
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p52 a54
  have h54 := heldSet a54 h52 (by decide)
  obtain ⟨p54,a58⟩ := a54.addi e h54.arg (.inr (valid 19 (by decide))) 11 (valid 11 (by decide)) 4 site54
  have h58 := heldSet a58 h54 (by decide)
  have pc : offset base 58 + (-2906 : BitVec 21).signExtend 64 = macPC base := by
    rw [offset,BitVec.add_assoc,macPC,BitVec.sub_eq_add_neg];rfl
  have al : (macPC base).toNat % 2 = 0 := by
    have := e.aligned
    rw [macPC,BitVec.toNat_sub]
    simp;omega
  obtain ⟨p58,entry,ra,f⟩ := a58.call e (-2906) site58 pc al
  exact ⟨_,run.trans (p28.trans (p30.trans (p32.trans (p36.trans (p40.trans (p44.trans
    (p48.trans (p52.trans (p54.trans p58))))))))),entry,ra,h58.call,f,
    (carried a58 (written a54 (by decide)) (by decide)).call (by decide),
    (written a58 (by decide)).call (by decide)⟩

#print axioms launch


end Quic.FinMessage.RISCV64
