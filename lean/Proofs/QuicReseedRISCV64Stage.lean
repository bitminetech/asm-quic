import Proofs.QuicReseedRISCV64Push


noncomputable section
namespace Quic.Reseed.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Reseed.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {off off' i j k n : Nat} {next v x y : Address}

def rd (p : Placement) (s : RAMMachine) (a : Address) := mappedBytes (view p s) a 8

def value (p : Placement) (s : RAMMachine) := packedWord (rd p s) (key s) (entropy s)

def Placed (p : Placement) (s t : RAMMachine) (n : Nat) :=
  ∀ i < n, rd p t (slot s (14 + i)) = value p s i

structure Stage (p : Placement) (base : Address) (s t : RAMMachine) (off n : Nat) : Prop where
  pos : At p base s t off
  sp : HasWord t 2 (stack s)
  bp : HasWord t 25 (node s)
  arg : HasWord t 10 (entropy s)
  init : Native.Initialized t
  frame : Frame s t (outer p s)
  slots : Slots p s t
  placed : Placed p s t n

theorem start (h : Pushed p base s t 13) : Stage p base s t 28 0 :=
  ⟨h.pos,h.sp,h.regs 10 (by decide),h.arg,h.init,h.frame,h.slots,by intro i hi;omega⟩

theorem written (_pos : At p base s (set t next k v) off') (nz : k ≠ 0) :
    HasWord (set t next k v) k v := wrote _ _ _ _ nz

theorem carried (_pos : At p base s (set t next k v) off') (h : HasWord t j x)
    (ne : xreg j ≠ xreg k) : HasWord (set t next k v) j x := h.keep ne

theorem Stage.temp (h : Stage p base s t off n)
    (pos : At p base s (set t next 5 v) off') :
    Stage p base s (set t next 5 v) off' n := by
  refine ⟨pos,h.sp.keep (by decide),h.bp.keep (by decide),h.arg.keep (by decide),?_,
    ⟨pos.frame.1,h.frame.2⟩,h.slots,h.placed⟩
  repeat apply Native.initialized_put
  exact h.init

theorem Stage.place (h : Stage p base s t off n) (e : Entry p base s perm) (hn : n < 11)
    (pos : At p base s (store p t next (slot s (14+n)) 8 (value p s n)) off') :
    Stage p base s (store p t next (slot s (14+n)) 8 (value p s n)) off' (n+1) := by
  have hi : 14+n < 25 := by omega
  refine ⟨pos,h.sp.stored,h.bp.stored,h.arg.stored,initializedStore h.init,slotFrame e hi h.frame pos.frame,
    Slots.save e h.slots (by omega) hi,?_⟩
  intro i le
  by_cases eq : i=n
  · subst i;exact storedWord e (slotGrant s hi) _
  exact (slotOther e hi (show 14 + i < 25 by omega) (by omega)).trans (h.placed i (by omega))

theorem Stage.source (h : Stage p base s t off n) (e : Entry p base s perm) (hi : i < 4)
    (src : a = key s ∨ a = entropy s) :
    rd p t (offset a (8 * i)) = rd p s (offset a (8 * i)) := by
  apply mapped_agrees
  intro j hj
  apply view_agrees h.frame
  rw [addOffset]
  rcases src with rfl|rfl
  · exact e.keySep _ (by omega)
  · exact fun inside => e.entropySep _ (by omega) (.inl inside)

theorem sourceAlign (e : Entry p base s perm) (hi : i < 4) (src : a = key s ∨ a = entropy s) :
    (offset a (8 * i)).toNat % 8 = 0 := by
  have endA : a.toNat + 32 ≤ 2^64 := by rcases src with rfl|rfl;exact e.keyEnd;exact e.entropyEnd
  have al : a.toNat % 8 = 0 := by rcases src with rfl|rfl;exact e.keyAligned;exact e.entropyAligned
  rw [offset,offset_nat _ _ (by omega)]
  omega

theorem reg25 (h : HasWord t 25 v) : reg t .x25 = v := by
  change t.regs.get? .x25 = some v at h
  simp [reg,h]

def access (base : Address) (off : Nat) (wr : Bool) (addr : Address) : Event :=
  ⟨offset base off,fetchWidth (offset base off) off,[(if wr then .write else .read,addr,8)]⟩

theorem Stage.put (h : Stage p base s t off k) (e : Entry p base s perm)
    (hk : k < 11) (word : HasWord t 5 (value p s k))
    (site : Certified off 2 (.STORE (BitVec.ofNat 12 (8 * (14+k)),rx 5,rx 2,8)))
    (addr : stack s + sign_extend (m:=64) (BitVec.ofNat 12 (8 * (14+k))) = slot s (14+k))
    (obs : observe (offset base off) off t = access base off true (slot s (14+k))) :
    ∃ u, Path base t [access base off true (slot s (14+k))] u ∧ Stage p base s u (off+2) (k+1) := by
  obtain ⟨path,pos⟩ := h.pos.store8 e h.sp word (.inr (valid 2 (by decide)))
    (.inr (valid 5 (by decide))) _ site addr (slotGrant s (by omega)) (slotAligned e (by omega))
  rw [obs] at path
  exact ⟨_,path,h.place e hk pos⟩

end Quic.Reseed.RISCV64
