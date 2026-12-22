import Proofs.QuicDeriveSecretX86Child

namespace Quic.DeriveSecret.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u : Cpu} {a : Val}


def transcript (s : Cpu) := payload s.mem.read (tls s) (count s)

theorem original (e : Entry link base s) :
    (digest (childMem s) (tls s + 704)).toList = hashed (transcript s) := by
  have bound : count s ≤ 7440 := e.layout.2.2.2.2.1
  have eq : tls s + 704 + 24 = offset (tls s) 728 := by rw [BitVec.add_assoc];rfl
  have same : memoryBytes (childMem s) (offset (tls s) 728) (count s) =
      memoryBytes s.mem (offset (tls s) 728) (count s) := by
    apply bytes_agree
    intro i hi
    rw [addOffset]
    exact freeByte e _ (tlsAway e (by omega))
  unfold digest
  rw [eq, show ((childMem s).readSize .q (tls s + 704 + 16)).toNat = count s from childCount e,same]
  rfl

def preserved (s t : Cpu) := ∀ p, stackFree s p → ¬region (tls s) 616 32 p →
  ¬region (tls s) 720 44 p → t.mem.read p = s.mem.read p

def saved (s t : Cpu) :=
  (∀ i < 6, t.mem.readSize .q (spillAddress s (i+1)) = s.regs.get (spillRegister i)) ∧
  t.mem.readSize .q s.regs.rsp = returnPC s

structure Resumed (base : Val) (s u : Cpu) : Prop where
  pc : u.rip = base + 37
  running : u.ms = none
  forward : u.flags.df = false
  bp : tls u = tls s
  sp : u.regs.rsp = s.regs.rsp - 88
  secret : u.regs.r12 = s.regs.rdi
  label : u.regs.r13 = s.regs.rsi
  length : u.mem.readSize .q (spillAddress s 11) = s.regs.rdx
  dst : u.mem.readSize .q (spillAddress s 10) = s.regs.rcx
  source : Matches u.mem.read (tls s) 616 (hashed (transcript s))
  frame : ∀ p, stackFree s p → ¬region (tls s) 616 32 p → u.mem.read p = s.mem.read p
  stack : saved s u

theorem outsideDigest (e : Entry link base s) {p : Val} (away : ¬region (tls s) 616 32 p) :
    outside p (tls s + 616).toNat 32 := by
  have eq : (tls s + 616).toNat = (tls s).toNat + 616 := tlsNat e (i:=616) (by decide)
  unfold outside
  by_cases h : p.toNat < (tls s + 616).toNat
  · exact .inl h
  by_cases g : (tls s + 616).toNat + 32 ≤ p.toNat
  · exact .inr g
  exfalso
  refine away ⟨p.toNat - ((tls s).toNat + 616),by omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [tlsNat e (by omega)]
  omega

theorem tlsExcluded (e : Entry link base s) {p : Val} (h : ¬stackFree s p)
    {k n : Nat} (fit : k+n ≤ 8168) : ¬region (tls s) k n p := by
  rintro ⟨i,hi,rfl⟩
  exact h (tlsAway e (by omega))

theorem resumed (e : Entry link base s) {pre body post}
    (h : Native.Run link (hashPC base) (child s) t pre body post) : Resumed base s t := by
  have df := Quic.MessageHash.X86_64.direction h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pc,sp,live,_,regs,out,frame⟩ := h
  have lo := e.stackLower
  have slot : (child s).regs.rsp.toNat = s.regs.rsp.toNat - 96 := slotNat e (n:=12) (by decide)
  have stack (i : Nat) (fit : i ≤ 11) :
      t.mem.readSize .q (spillAddress s i) = (childMem s).readSize .q (spillAddress s i) := by
    apply read_word_unchanged
    intro j hj
    have pos := slotByte e (n:=i) (by omega) (j:=j) hj
    apply frame
    · apply outsideDigest e
      apply tlsExcluded e _ (by decide)
      unfold stackFree outside
      omega
    · unfold outside
      omega
  refine ⟨pc.trans ((childReturn s).trans (congrArg (· + 37) e.pc)),live,df.trans e.forward,
    congrArg (fun r => r.2.1) regs,?_,congrArg (fun r => r.2.2.1) regs,
    congrArg (fun r => r.2.2.2.1) regs,?_,?_,?_,?_,?_,?_⟩
  · rw [sp]
    change s.regs.rsp - 96 + 8 = _
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    rfl
  · rw [stack _ (by decide),childMem,savedArgs,read_other_word e _ _ (by decide) (by decide) (by decide),
      read_other_word e _ _ (by decide) (by decide) (by decide)]
    exact read_write_word _ _ _
  · rw [stack _ (by decide),childMem,read_other_word e _ _ (by decide) (by decide) (by decide)]
    exact read_write_word _ _ _
  · apply matches_collect (n:=32)
    exact out.trans (original e)
  · intro p free away
    apply Eq.trans (frame p (outsideDigest e away) ?_) (freeByte e p free)
    unfold stackFree outside at *
    omega
  · intro i hi
    rw [stack _ (by omega),childMem,savedArgs,firstMem,
      read_other_word e _ _ (by omega) (by decide) (by omega),
      read_other_word e _ _ (by omega) (by decide) (by omega),
      read_other_word e _ _ (by omega) (by decide) (by omega)]
    exact savedWord e 6 (by decide) hi
  · have eq := stack 0 (by decide)
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at eq
    apply eq.trans
    apply read_word_unchanged
    intro i hi
    apply childAway e
    have p := slotByte e (n:=0) (by decide) hi
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at p
    unfold outside
    omega

#print axioms resumed
end Quic.DeriveSecret.X86_64
