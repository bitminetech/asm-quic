import Proofs.QuicDeriveSecretMemory
import Proofs.QuicDeriveSecretX86Frame

namespace Quic.DeriveSecret.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u : Cpu} {a : Val}


def adjust (s : Cpu) : Cpu :=
  let p := afterPush .currentUnix s 6
  { p with regs := {p.regs with rsp := s.regs.rsp - 88}
           flags := Flags.sub .q p.regs.rsp 40 p.flags
           rip := s.rip + 14 }

def firstMem (s : Cpu) := (spills s 6).writeSize .q (spillAddress s 11) s.regs.rdx
def savedArgs (s : Cpu) := (firstMem s).writeSize .q (spillAddress s 10) s.regs.rcx

def argument (s : Cpu) : Cpu :=
  let p := adjust s
  { p with regs := {p.regs with r12 := s.regs.rdi, r13 := s.regs.rsi, rdi := tls s},
           mem := savedArgs s, rip := s.rip + 32 }

def childMem (s : Cpu) := (savedArgs s).writeSize .q (spillAddress s 12) (s.rip + 37)

def child (s : Cpu) : Cpu :=
  let p := argument s
  { p with regs := {p.regs with rsp := spillAddress s 12}
           rip := hashPC s.rip
           mem := childMem s }

theorem childAway (e : Entry link base s) (p : Val) (sep : outside p (s.regs.rsp.toNat - 96) 96) :
    (childMem s).read p = s.mem.read p :=
  (writeAway e _ _ p (n := 12) (by decide) (by decide) sep).trans (
    (writeAway e _ _ p (n:=10) (by decide) (by decide) sep).trans (
      (writeAway e _ _ p (n:=11) (by decide) (by decide) sep).trans (prologueAway e 6 (by decide) sep)))

theorem freeByte (e : Entry link base s) (p : Val) (sep : stackFree s p) :
    (childMem s).read p = s.mem.read p := by
  apply childAway e
  have := e.stackLower
  unfold stackFree outside at *
  omega

theorem childHeader (e : Entry link base s) (n : Nat) (hn : n ≤ 16) :
    (childMem s).readSize .q (tls s + 704 + BitVec.ofNat 64 n) =
      s.mem.readSize .q (tls s + 704 + BitVec.ofNat 64 n) := by
  apply read_word_unchanged
  intro i hi
  apply freeByte e
  change stackFree s (offset (tls s) 704 + BitVec.ofNat 64 n + BitVec.ofNat 64 i)
  rw [addOffset,addOffset]
  exact tlsAway e (by omega)

theorem childReturn (s : Cpu) : returnPC (child s) = s.rip + 37 := read_write_word _ _ _

theorem childCount (e : Entry link base s) : Native.countAt (child s) = count s :=
  congrArg BitVec.toNat (childHeader e 16 (by decide))

theorem childPublic (e : Entry link base s) (f : Entry link base t) (pub : Public s t) :
    Native.Public (child s) (child t) := by
  have same := e.pc.trans f.pc.symm
  have ret : returnPC (child s) = returnPC (child t) := by rw [childReturn,childReturn,same]
  exact ⟨⟨congrArg hashPC same,congrArg (· - 96) pub.1,pub.2.1,ret⟩,
    (childCount e).trans (pub.2.2.2.1.trans (childCount f).symm)⟩

theorem childLayout (e : Entry link base s) :
    tlsLayout (childMem s) (tls s + 704) (tls s + 616) := by
  have zero := childHeader e 0 (by decide)
  simp only [BitVec.add_zero] at zero
  obtain ⟨a,b,c,d,f,g⟩ := e.layout
  exact ⟨a,b,zero.trans c,(childHeader e 8 (by decide)).trans d,
    Nat.le_trans (Nat.le_of_eq (childCount e)) f,g⟩

theorem childEntry (e : Entry link base s) : Native.Entry link (hashPC base) (child s) := by
  have hashLen : (image link).length = 48 := by cases link <;> rfl
  have lo := e.stackLower
  have hi := e.stackUpper
  have tlsEnd := e.tlsEnd
  have sep := e.separate
  have al := e.stackAlign
  have sp : (child s).regs.rsp.toNat = s.regs.rsp.toNat - 96 := slotNat e (n := 12) (by decide)
  have input : ((child s).regs.rdi + 704).toNat = (tls s).toNat + 704 := tlsNat e (i := 704) (by decide)
  have output : ((child s).regs.rdi + 616).toNat = (tls s).toNat + 616 := tlsNat e (i := 616) (by decide)
  have away (p : Val) (h : stackFree s p ∧ tlsFree s p) :
      outside p ((child s).regs.rsp.toNat - 600) 608 ∧ outside p ((child s).regs.rdi + 616).toNat 32 := by
    unfold stackFree tlsFree outside at *
    omega
  refine ⟨⟨congrArg hashPC e.pc,e.running,?_,?_,?_,by omega,by omega,by omega,childLayout e,
    by omega,by omega,fun i hi => away _ (e.hashSeparate i hi)⟩,
    e.hashValid 33 (by omega),e.hashEnd,tlsEnd,?_,e.shaEnd,e.shaCanonical,
    fun p hp => away _ (e.shaSeparate p hp),?_⟩
  · refine (bytes_agree _ _ _ _ ?_).trans e.hashImage
    intro i hi
    exact freeByte e _ (e.hashSeparate i hi).1
  · apply e.shaCanonical
    unfold Native.inside
    have h : 0 < Crypto.X86_64.image.size := by decide +kernel
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right h⟩
  · change canonical (returnPC (child s)) = true
    rw [childReturn,e.pc]
    exact e.codeValid 37 (by decide)
  · intro i hi
    have v : Native.inside (offset (shaPC link base) i) (shaPC link base) Crypto.X86_64.image.size := by
      unfold Native.inside offset
      have := e.shaEnd
      rw [offset_nat _ _ (by omega)]
      omega
    exact (freeByte e _ (e.shaSeparate _ v).1).trans (e.shaLoaded i hi)
  · intro p hp
    rcases hp with code | data | stack
    · obtain ⟨lo',hi'⟩ := code
      let i := p.toNat - (hashPC base).toNat
      have fit : i < (image link).length := by unfold i;omega
      have eq : offset (hashPC base) i = p := by
        apply BitVec.eq_of_toNat_eq
        unfold offset
        rw [offset_nat _ _ (by unfold i;omega)]
        unfold i;omega
      exact eq ▸ e.hashValid i fit
    · apply e.tlsValid
      exact fun h => h.elim (Nat.not_lt.mpr data.1) (Nat.not_le.mpr data.2)
    · apply e.stackValid
      unfold stackFree outside
      obtain ⟨l,u⟩ := stack
      have ss : ((child s).regs.rsp - 600).toNat = (child s).regs.rsp.toNat - 600 := by
        rw [BitVec.toNat_sub_of_le (by change 600 ≤ (child s).regs.rsp.toNat;omega)]
        rfl
      omega

#print axioms childEntry
end Quic.DeriveSecret.X86_64
