import Proofs.QuicRandomRISCV64Head


noncomputable section
namespace Quic.Random.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Random.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {off off' i j k n : Nat} {next v x y : Address}

variable {z : RAMMachine}

def value (p : Placement) (s z : RAMMachine) := packedWord (rd p z) (key s)

def Placed (p : Placement) (s z t : RAMMachine) (n : Nat) :=
  ∀ i < n, rd p t (slot s (14 + i)) = value p s z i

structure Stage (p : Placement) (base : Address) (s z t : RAMMachine) (off n : Nat) : Prop where
  pos : At p base s t off
  sp : HasWord t 2 (stack s)
  bp : HasWord t 25 (node s)
  cur : HasWord t 18 (reg z .x18)
  rem : HasWord t 19 (reg z .x19)
  init : Native.Initialized t
  mem : ∀ i, ¬outer p s i → t.mem[i]? = z.mem[i]?
  slots : Slots p s t
  placed : Placed p s z t n

theorem start (e : Entry p base s perm) (h : Head p base s i n z) (pos : 0 < n) :
    ∃ t, Path base z [quiet base 32] t ∧ Stage p base s z t 36 0 := by
  have test := h.test e
  simp only [if_neg (Nat.ne_of_gt pos)] at test
  have cur : HasWord z 18 (reg z .x18) := by
    simp only [reg,h.cur,Option.getD_some];exact h.cur
  have rem : HasWord z 19 (reg z .x19) := by
    simp only [reg,h.rem,Option.getD_some];exact h.rem
  refine ⟨_,test.1,test.2,(show HasWord z 2 (stack s) from h.sp).skip,
    (show HasWord z 25 (node s) from h.bp).skip,cur.skip,rem.skip,?_,fun _ _ => rfl,h.slots,?_⟩
  · repeat apply Native.initialized_put
    exact h.init
  · intro i hi;omega

theorem Stage.temp (h : Stage p base s z t off n)
    (pos : At p base s (set t next 5 v) off') :
    Stage p base s z (set t next 5 v) off' n := by
  refine ⟨pos,h.sp.keep (by decide),h.bp.keep (by decide),h.cur.keep (by decide),h.rem.keep (by decide),?_,
    h.mem,h.slots,h.placed⟩
  repeat apply Native.initialized_put
  exact h.init

theorem Stage.place (h : Stage p base s z t off n) (e : Entry p base s perm) (hn : n < 8)
    (pos : At p base s (store p t next (slot s (14+n)) 8 (value p s z n)) off') :
    Stage p base s z (store p t next (slot s (14+n)) 8 (value p s z n)) off' (n+1) := by
  have hi : 14+n < 28 := by omega
  refine ⟨pos,h.sp.stored,h.bp.stored,h.cur.stored,h.rem.stored,initializedStore h.init,?_,
    Slots.save e h.slots (by omega) hi,?_⟩
  · intro idx sep
    refine Eq.trans ?_ (h.mem idx sep)
    apply patch_outside (stage t next) (p.physical (slot s (14+n))) 8 (value p s z n)
    intro j hj eq
    have own := slotOwn p s hi hj
    rw [e.contiguous _ 8 (slotGrant _ hi) _ hj] at own
    exact sep (eq.symm ▸ own)
  intro i le
  by_cases eq : i=n
  · subst i;exact storedWord e (slotGrant s hi) _
  exact (slotOther e hi (show 14 + i < 28 by omega) (by omega)).trans (h.placed i (by omega))

theorem Stage.source (h : Stage p base s z t off n) (e : Entry p base s perm) (hi : i < 5) :
    rd p t (offset (key s) (8 * i)) = rd p z (offset (key s) (8 * i)) := by
  apply mapped_agrees
  intro j hj
  apply congrArg (fun x : Option (BitVec 8) => x.getD 0)
  apply h.mem
  by_cases small : i < 4
  · rw [addOffset]
    exact fun hit => e.keySep _ (by omega) (.inl hit)
  · have eq : i = 4 := by omega
    subst i
    exact (e.counterSep j hj).1

theorem sourceAlign (e : Entry p base s perm) (hi : i < 5) :
    (offset (key s) (8 * i)).toNat % 8 = 0 := by
  have := e.keyEnd
  have al := e.keyAligned
  rw [offset,offset_nat _ _ (by omega)]
  omega

theorem reg25 (h : HasWord t 25 v) : reg t .x25 = v := by
  change t.regs.get? .x25 = some v at h
  simp [reg,h]

def access (base : Address) (off : Nat) (wr : Bool) (addr : Address) : Event :=
  ⟨offset base off,fetchWidth (offset base off) off,[(if wr then .write else .read,addr,8)]⟩

theorem Stage.put (h : Stage p base s z t off k) (e : Entry p base s perm)
    (hk : k < 8) (word : HasWord t 5 (value p s z k))
    (site : Certified off 2 (.STORE (BitVec.ofNat 12 (8 * (14+k)),rx 5,rx 2,8)))
    (addr : stack s + sign_extend (m:=64) (BitVec.ofNat 12 (8 * (14+k))) = slot s (14+k))
    (obs : observe (offset base off) off t = access base off true (slot s (14+k))) :
    ∃ u, Path base t [access base off true (slot s (14+k))] u ∧ Stage p base s z u (off+2) (k+1) ∧
      HasWord u 5 (value p s z k) := by
  obtain ⟨path,pos⟩ := h.pos.store8 e h.sp word (.inr (valid 2 (by decide)))
    (.inr (valid 5 (by decide))) _ site addr (slotGrant s (by omega)) (slotAligned e (by omega))
  rw [obs] at path
  exact ⟨_,path,h.place e hk pos,word.stored⟩

end Quic.Random.RISCV64
