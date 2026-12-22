import Proofs.QuicReseedX86Prefix
import Proofs.QuicReseedMemory
namespace Quic.Reseed.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Reseed.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {m : Mem} {n i : Nat}

def value (s : Cpu) := packedWord (s.mem.readSize .q) (key s) (entropy s)
def Saves (s : Cpu) (m : Mem) :=
  (∀ i < 6, m.readSize .q (spillAddress s (i+1)) = s.regs.get (spillRegister i)) ∧
  m.readSize .q s.regs.rsp = returnPC s

structure Stage (s : Cpu) (m : Mem) (n : Nat) : Prop where
  away : ∀ p, outside p (s.regs.rsp.toNat-192) 192 → m.read p = s.mem.read p
  saves : Saves s m
  placed : ∀ i < n, m.readSize .q (spillAddress s (19-i)) = value s i

theorem initial (e : Entry win base s) : Stage s (adjust s).mem 0 := by
  refine ⟨fun _ h => prologueAway e 6 (by decide) h,⟨fun _ hi => savedWord e 6 (by decide) hi,?_⟩,by simp⟩
  apply read_word_unchanged
  intro i hi
  apply prologueAway e 6 (by decide)
  have := e.stackLower
  have := e.stackUpper
  unfold outside
  rw [offset_nat _ _ (by omega)]
  omega

theorem Stage.free (h : Stage s m n) (e : Entry win base s) {p : Val} (hp : stackFree s p) :
    m.read p = s.mem.read p := by
  apply h.away
  have := e.stackLower
  unfold stackFree outside at *
  omega

theorem Stage.code (h : Stage s t.mem n) (e : Entry win base s) :
    readsImage t.mem.read base (text win) :=
  imageKept e (fun _ sep _ => h.free e sep)

theorem Stage.source (h : Stage s m n) (e : Entry win base s)
    (src : a = key s ∨ a = entropy s) (hi : i < 4) :
    m.readSize .q (offset a (8*i)) = s.mem.readSize .q (offset a (8*i)) := by
  apply read_word_unchanged
  intro j hj
  apply h.free e
  have limit : a.toNat + 32 ≤ 2^64 := by rcases src with rfl|rfl;exact e.keyEnd;exact e.entropyEnd
  have addr : Native.inside (offset a (8*i) + BitVec.ofNat 64 j) a 32 := by
    unfold Native.inside offset
    rw [BitVec.add_assoc,← BitVec.ofNat_add,offset_nat _ _ (by omega)]
    omega
  rcases src with rfl|rfl
  · exact (e.separate _ addr).1
  · exact (e.entropyFree _ addr).1

theorem Stage.write (h : Stage s m n) (e : Entry win base s) {v : Val} (k : Nat)
    (fit : n ≤ 11) (slot : k = 19-n ∧ n < 11 ∨ k = 24 ∧ n = 11)
    (val : n < 11 → v = value s n) :
    Stage s (m.writeSize .q (spillAddress s k) v) (min 11 (n+1)) := by
  have bound : 8 ≤ k ∧ k ≤ 24 := by omega
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro p sep
    rw [writeAway e _ _ _ (by omega) bound.2 sep,h.away _ sep]
  · intro i hi
    rw [read_other_word e _ _ (by omega) bound.2 (by omega),h.saves.1 _ hi]
  · have same := read_other_word e m v (i:=0) (by decide) bound.2 (by omega)
    simp only [spillAddress,Nat.mul_zero,BitVec.sub_zero] at same
    exact same.trans h.saves.2
  · intro i hi
    by_cases eq : i = n
    · subst i
      rw [show 19-n = k by omega, read_write_word,val (by omega)]
    rw [read_other_word e _ _ (by omega) bound.2 (by omega),h.placed _ (by omega)]

theorem Stage.packed (h : Stage s m 11) :
    Packed (s.mem.readSize .q) (m.readSize .q) (key s) (entropy s) (block s) := by
  intro i hi
  have eq : offset (block s) (8*i) = spillAddress s (19-i) := by
    unfold offset block spillAddress
    have k : BitVec.ofNat 64 (8*(19-i)) + BitVec.ofNat 64 (8*i) = 152 := by
      rw [← BitVec.ofNat_add,show 8*(19-i)+8*i = 152 by omega];rfl
    rw [← k,← BitVec.sub_sub,BitVec.sub_add_cancel]
  rw [eq]
  exact h.placed _ hi

end Quic.Reseed.X86_64
