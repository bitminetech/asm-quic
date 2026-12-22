import Proofs.QuicSendVNRISCV64Restore
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {i j k n off : Nat} {v : Address}

def touch (base : Address) (off : Nat) (wr : Bool) (a : Address) (width : Nat) : Event :=
  ⟨offset base off,fetchWidth (offset base off) off,[(if wr then .write else .read,a,width)]⟩

theorem reg5 (h : HasWord t 5 v) : reg t .x5 = v := by
  change t.regs.get? .x5 = some v at h
  simp [reg,h]

theorem reg6 (h : HasWord t 6 v) : reg t .x6 = v := by
  change t.regs.get? .x6 = some v at h
  simp [reg,h]

theorem reg12 (h : HasWord t 12 v) : reg t .x12 = v := by
  change t.regs.get? .x12 = some v at h
  simp [reg,h]

theorem reg13 (h : HasWord t 13 v) : reg t .x13 = v := by
  change t.regs.get? .x13 = some v at h
  simp [reg,h]

theorem reg15 (h : HasWord t 15 v) : reg t .x15 = v := by
  change t.regs.get? .x15 = some v at h
  simp [reg,h]

theorem reg19 (h : HasWord t 19 v) : reg t .x19 = v := by
  change t.regs.get? .x19 = some v at h
  simp [reg,h]

theorem reg20 (h : HasWord t 20 v) : reg t .x20 = v := by
  change t.regs.get? .x20 = some v at h
  simp [reg,h]

theorem reg21 (h : HasWord t 21 v) : reg t .x21 = v := by
  change t.regs.get? .x21 = some v at h
  simp [reg,h]

theorem reg22 (h : HasWord t 22 v) : reg t .x22 = v := by
  change t.regs.get? .x22 = some v at h
  simp [reg,h]

theorem reg25 (h : HasWord t 25 v) : reg t .x25 = v := by
  change t.regs.get? .x25 = some v at h
  simp [reg,h]

theorem reg26 (h : HasWord t 26 v) : reg t .x26 = v := by
  change t.regs.get? .x26 = some v at h
  simp [reg,h]

theorem endian (p : Placement) (t : RAMMachine) :
    LittleEndian (rd p t) (view p t).byteAt := mapped_octet _

theorem Entry.outside (e : Entry p base s perm) (bound : b.toNat+n ≤ 2^64)
    (within : ∀ i, owns p b n i → writes p s i)
    (sep : Outside a b n) : ¬ owns p b n (p.physical a).toNat := by
  intro own
  have active := within _ own
  obtain ⟨i,hi,eq⟩ := own
  have hit : a = offset b i := e.unique _ _ active (BitVec.eq_of_toNat_eq eq.symm)
  unfold Outside at sep
  rw [hit,offset,offset_nat _ _ (by omega)] at sep
  omega

theorem Entry.stackSep (e : Entry p base s perm) (ha : stackFree s a) :
    ¬outer p s (p.physical a).toNat ∧ ¬owns p (stack s-704) 704 (p.physical a).toNat := by
  have lo := e.lower
  have hi := stackNat e
  have low : (stack s-704).toNat = (stackPointer s).toNat-864 := by
    rw [BitVec.toNat_sub];simp;omega
  unfold stackFree at ha
  exact ⟨e.outside (by omega : (stack s).toNat+160 ≤ 2^64) (fun _ h => .inl h)
      (by unfold Outside;omega),
    e.outside (by omega : (stack s-704).toNat+704 ≤ 2^64) (fun _ h => .inr (.inl h))
      (by unfold Outside;omega)⟩

theorem Entry.clear (e : Entry p base s perm) (ha : free p s a) :
    ¬writes p s (p.physical a).toNat := by
  obtain ⟨x,y⟩ := e.stackSep ha.1
  have counter := e.outside (by rw [e.geometry.ctrNat];exact e.geometry.node.bound)
    (fun _ h => .inr (.inr (.inl h))) ha.2.1
  have queue := e.outside e.geometry.queue.bound (fun _ h => .inr (.inr (.inr h))) ha.2.2
  exact fun h => h.elim x (fun h => h.elim y (fun h => h.elim counter queue))

theorem At.clearRead (h : At p base s t off) (e : Entry p base s perm) (ha : free p s a) :
    (view p t).byteAt a = (view p s).byteAt a :=
  congrArg (fun z : Option (BitVec 8) => z.getD 0) (h.frame.2 _ (e.clear ha))

theorem At.read (h : At p base s t off) (e : Entry p base s perm)
    (src : Slice (fun a => free p s a ∧ True) a k) (fit : i+8 ≤ k) :
    mappedBytes (view p t) (offset a i) 8 = rd p s (offset a i) := by
  apply mapped_agrees
  intro j hj
  exact h.clearRead e (src.word i fit j hj).1

theorem alignedOffset (a : Address) (al : a.toNat % 8 = 0) (i : Nat) (hi : i%8 = 0) :
    (offset a i).toNat % 8 = 0 := by
  simp only [offset,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem headerRead (e : Entry p base s perm) (hi : i+8 ≤ 32) (al : i%8 = 0) :
    readAt p s (offset (pointers s).header i) 8 :=
  .inr (.inr (.inr (.inr (.inl ⟨.inr rfl,i,hi,rfl,alignedOffset _ e.geometry.headerAlign _ al⟩))))

theorem initializedSet {next : Address} (h : Native.Initialized t) :
    Native.Initialized (set t next k v) := by
  unfold set stage
  repeat apply Native.initialized_put
  exact h

end Quic.SendVN.RISCV64
