import Proofs.QuicPeerIDOkX86Scalar
import Proofs.QuicPeerIDOkMemory
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


@[simp] theorem cmpB (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval, Value.trunc_q]

@[simp] theorem cmpNE (a b : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q a b f) = decide (a.toNat ≠ b.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.trunc_q, Value.isZero]
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq, ← BitVec.toNat_inj]
  bv_omega

@[simp] theorem cmpA (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  change (!(Cc.eval .b (Flags.sub .q a b f)) && Cc.eval .ne (Flags.sub .q a b f)) = _
  rw [cmpB, cmpNE]
  by_cases h : b.toNat < a.toNat
  · simp [h, show ¬a.toNat < b.toNat from by omega, show a.toNat ≠ b.toNat from by omega]
  · by_cases h' : a.toNat < b.toNat
    · simp [h, h']
    · simp [h, h', show a.toNat = b.toNat from by omega]


def scratchFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat-856) 808
def Stable (s : Cpu) (m : Mem) :=
  ∀ a, scratchFree s a → m.read a = (spills s 6).read a

variable {m : Mem}

theorem Stable.away (h : Stable s m) (e : Entry win base s) (sp : stackFree s a) :
    m.read a = s.mem.read a := by
  have lo := e.stackLower
  refine (h _ ?_).trans (prologueAway e 6 (by decide) ?_)
  all_goals unfold scratchFree stackFree outside at * <;> omega

theorem Stable.tlsWord (h : Stable s m) (e : Entry win base s) (i : Nat) (hi : i+8 ≤ 704) :
    m.readSize .q (offset (tls s) i) = s.mem.readSize .q (offset (tls s) i) := by
  apply read_word_unchanged
  intro j hj
  apply h.away e
  apply (e.separate _ _).1
  have last := e.tlsEnd
  unfold Native.inside
  rw [show offset (tls s) i + BitVec.ofNat 64 j = offset (tls s) (i+j) from plus _ _ _,
      offset,offset_nat _ _ (by omega)]
  omega

theorem Stable.code (h : Stable s t.mem) (e : Entry win base s) :
    readsImage t.mem.read base (text win) := imageKept e (fun _ ha => h.away e ha)

structure Chosen (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + (if size s ≤ 42 then 30 else 144)
  live : t.ms = none
  forward : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-344
  bp : t.regs.rbp = tls s
  length : t.regs.r12 = BitVec.ofNat 64 (size s)
  saved : t.mem = spills s 6

def prefixLog (base : Val) (s : Cpu) :=
  (saveLog base s.regs.rsp 6 ++ [⟨base+10,7,[]⟩]) ++
  [⟨base+17,7,[(.read,tls s+312,8)]⟩,⟨base+24,4,[]⟩,⟨base+28,2,[]⟩]

theorem choose (e : Entry win base s) :
    ∃ t, Path base s (prefixLog base s) t ∧ Chosen base s t := by
  have stable : Stable s (spills s 6) := fun _ _ => rfl
  have code := prologueImage e 6 (by decide)
  have pc : (adjust s).rip = base+17 := congrArg (·+17) e.pc
  have l : (adjust s).ms = none := e.running
  have a := single17 (s:=adjust s) code pc l
  have pc24 : (op17 (adjust s)).rip = base+24 := by
    rw [op17];simp only [pc,BitVec.add_assoc];rfl
  have b := single24 (s:=op17 (adjust s)) code pc24 l
  let u := op24 (op17 (adjust s))
  have pc28 : u.rip = base+28 := by
    change (op17 (adjust s)).rip+4 = _
    rw [pc24,BitVec.add_assoc];rfl
  have read : (op17 (adjust s)).regs.r12 = s.mem.readSize .q (tls s+312) :=
    stable.tlsWord e 312 (by decide)
  have keyLen : u.regs.r12 = BitVec.ofNat 64 (size s) := by
    rw [size,BitVec.ofNat_toNat];exact read
  have test : Cc.a.eval u.flags = decide (42 < size s) := by
    change Cc.a.eval (Flags.sub .q (op17 (adjust s)).regs.r12 42 _) = _
    rw [cmpA,read]
    rfl
  have forward : u.flags.df = false := e.forward
  by_cases short : size s ≤ 42
  · have c := single28No (s:=u) code pc28 l (test.trans (decide_eq_false (by omega)))
    refine ⟨_,(prefixPath e).trans (a.trans (b.trans c)),?_,l,forward,rfl,rfl,keyLen,rfl⟩
    change u.rip+2 = _
    rw [pc28,if_pos short,BitVec.add_assoc];rfl
  · have target : u.rip+2+114 = base+144 := by
      rw [pc28,BitVec.add_assoc,BitVec.add_assoc];rfl
    have valid : canonical (u.rip+2+114) = true := by
      rw [target];exact e.codeValid 144 (by decide)
    have c := single28Yes (s:=u) code pc28 l (test.trans (decide_eq_true (by omega))) valid
    refine ⟨_,(prefixPath e).trans (a.trans (b.trans c)),?_,l,forward,rfl,rfl,keyLen,rfl⟩
    rw [if_neg short]
    exact target

end Quic.PeerIDOk.X86_64
