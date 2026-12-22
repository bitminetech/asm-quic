import Proofs.QuicRandomX86Begin
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {off n k i j : Nat} {v : Cpu} {m l : Mem} {p x : Val}

def value (s t : Cpu) := packedWord (t.mem.readSize .q) (key s)

def SameOutput (s t : Cpu) (m : Mem) :=
  ∀ p, ¬dstFree s p → m.read p = t.mem.read p

def Placed (s t : Cpu) (m : Mem) (n : Nat) :=
  ∀ i < n, m.readSize .q (spillAddress s (21-i)) = value s t i

structure Stage (s t : Cpu) (m : Mem) (n : Nat) : Prop where
  stable : Stable s m
  outside : ∀ p, stackFree s p → m.read p = t.mem.read p
  placed : Placed s t m n

theorem scratchByte (e : Entry win base s) (lo : 7 ≤ k) (hi : k ≤ 26) (hj : j < 8) :
    ¬scratchFree s (spillAddress s k + BitVec.ofNat 64 j) := by
  have eq := slotByte e hi hj
  have := e.stackLower
  unfold scratchFree outside;omega

theorem scratchWrite (e : Entry win base s) (lo : 7 ≤ k) (hi : k ≤ 26) (sep : scratchFree s p) :
    (m.writeSize .q (spillAddress s k) x).read p = m.read p := by
  apply writeN_outside
  intro i h eq
  exact scratchByte e lo hi (j:=i) h (eq ▸ sep)

theorem Stable.write (h : Stable s m) (e : Entry win base s) (lo : 7 ≤ k) (hi : k ≤ 26) :
    Stable s (m.writeSize .q (spillAddress s k) x) := by
  intro p sep hc hd
  rw [scratchWrite e lo hi sep,h _ sep hc hd]

theorem scratch (h : stackFree s p) : scratchFree s p := by
  unfold stackFree outside at h
  unfold scratchFree outside;omega

theorem Stage.source (h : Stage s t m n) (e : Entry win base s) (hi : i < 5) :
    m.readSize .q (offset (key s) (8*i)) = t.mem.readSize .q (offset (key s) (8*i)) := by
  apply read_word_unchanged
  intro j hj
  apply h.outside
  rw [show offset (key s) (8*i) + BitVec.ofNat 64 j = offset (key s) (8*i+j) from plus _ _ _]
  apply (e.separate _ _).1
  unfold Native.inside
  rw [keyNat e (by omega)]
  omega

theorem Stage.write (h : Stage s t m n) (e : Entry win base s) (hi : n < 8) (slot : k = 21-n)
    (val : x = value s t n) : Stage s t (m.writeSize .q (spillAddress s k) x) (n+1) := by
  have lo : 7 ≤ k := by omega
  have fit : k ≤ 26 := by omega
  refine ⟨h.stable.write e lo fit,?_,?_⟩
  · intro p sep
    rw [scratchWrite e lo fit (scratch sep),h.outside _ sep]
  · intro i le
    by_cases eq : i = n
    · subst i
      rw [← slot,read_write_word,val]
    rw [read_other_word e _ _ (by omega) fit (by omega),h.placed _ (by omega)]

theorem Placed.packed (h : Placed s t m 8) :
    Packed (t.mem.readSize .q) (m.readSize .q) (key s) (buf s) := by
  intro i hi
  have eq : offset (buf s) (8*i) = spillAddress s (21-i) := by
    unfold offset buf spillAddress
    have k : BitVec.ofNat 64 (8*(21-i)) + BitVec.ofNat 64 (8*i) = 168 := by
      rw [← BitVec.ofNat_add,show 8*(21-i)+8*i = 168 by omega];rfl
    rw [← k,← BitVec.sub_sub,BitVec.sub_add_cancel]
  rw [eq]
  exact h _ hi

structure At (base : Val) (s t u : Cpu) (pcOff n : Nat) : Prop where
  pc : u.rip = offset base pcOff
  live : u.ms = none
  df : u.flags.df = false
  sp : u.regs.rsp = s.regs.rsp-200
  node : u.regs.r15 = s.regs.r15
  cursor : u.regs.rbp = t.regs.rbp
  count : u.regs.r12 = t.regs.r12
  data : Stage s t u.mem n

theorem testContinue (h : Head base s off n t) :
    At base s t (op26No (op23 t)) 32 0 := by
  refine ⟨?_,h.live,h.df,h.sp,h.node,rfl,rfl,h.stable,fun _ _ => rfl,by intro i hi;omega⟩
  change (op23 t).rip+6 = _
  rw [h.pc26,BitVec.add_assoc];rfl

end Quic.Random.X86_64
