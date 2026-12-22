import Proofs.QuicRandomX86Stable
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {off n : Nat}

def start (s : Cpu) := op20 (op17 (adjust s))

def pre (base sp : Val) := (saveLog base sp 6 ++ [⟨base+10,7,[]⟩]) ++
  [⟨base+17,3,[]⟩,⟨base+20,3,[]⟩]

theorem beginPath (e : Entry win base s) :
    Path base s (pre base s.regs.rsp) (start s) ∧
    Head base s 0 (size s) (start s) ∧
    (start s).mem.readSize .q (counter s) = s.mem.readSize .q (counter s) := by
  have code := prologueImage e 6 (by decide)
  have pc : (adjust s).rip = base+17 := congrArg (·+17) e.pc
  have p := single17 (s:=adjust s) code pc e.running
  have pc' : (op17 (adjust s)).rip = base+20 := by
    change (adjust s).rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := single20 (s:=op17 (adjust s)) code pc' e.running
  refine ⟨(prefixPath e).trans (p.trans q),⟨?_,e.running,e.forward,rfl,rfl,?_,?_,Nat.zero_add _,?_⟩,?_⟩
  · change (op17 (adjust s)).rip+3 = _
    rw [pc',BitVec.add_assoc];rfl
  · exact (BitVec.add_zero _).symm
  · change s.regs.rsi = BitVec.ofNat 64 s.regs.rsi.toNat
    simp
  · intro a _ _ _;rfl
  · apply read_word_unchanged
    intro j hj
    have ctr : Native.inside (counter s + BitVec.ofNat 64 j) (key s) 40 := by
      have := e.keyEnd
      unfold Native.inside
      rw [offset_nat,ctrNat e]
      · omega
      · rw [ctrNat e];omega
    have sep := (e.separate _ ctr).1
    apply prologueAway e 6 (by decide)
    have lo := e.stackLower
    unfold stackFree outside at sep
    unfold outside;omega

theorem zeroFlag (x : Val) (bit : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q x bit f) = decide (x = 0) := by
  simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,allOnes]
  apply Bool.eq_iff_iff.mpr
  simp

theorem Head.tested (h : Head base s off n t) : Cc.e.eval (op23 t).flags = decide (n = 0) := by
  change Cc.e.eval (Flags.logic .q t.regs.r12 t.undefBit.1 t.flags) = _
  rw [zeroFlag,h.count]
  have lim : n < 2^64 := by have := h.extent;unfold size at *;omega
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro eq
    have z := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lim] at z
    exact z
  · rintro rfl;rfl

def testLog (base : Val) : List Event := [⟨base+23,3,[]⟩,⟨base+26,6,[]⟩]

theorem Head.pc26 (h : Head base s off n t) : (op23 t).rip = base+26 := by
  change t.rip+3 = _
  rw [h.pc,BitVec.add_assoc];rfl

theorem Head.continuePath (h : Head base s off n t) (e : Entry win base s) (pos : 0 < n) :
    Path base t (testLog base) (op26No (op23 t)) := by
  have code := h.stable.code e
  exact (single23 code h.pc h.live).trans (single26No (s:=op23 t) code h.pc26 h.live
    (by rw [h.tested];simp [Nat.ne_of_gt pos]))

structure Back (win : Bool) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+245
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp-200
  code : readsImage t.mem.read base (text win)
  stack : (∀ i < 6, t.mem.readSize .q (spillAddress s (i+1)) = s.regs.get (spillRegister i)) ∧
    t.mem.readSize .q s.regs.rsp = returnPC s

theorem Head.stopPath (h : Head base s off 0 t) (e : Entry win base s) :
    Path base t (testLog base) (op26Yes (op23 t)) ∧ Back win base s (op26Yes (op23 t)) := by
  have code := h.stable.code e
  have jump : (op23 t).rip + 6#64 + 213#64 = base+245 := by rw [h.pc26,BitVec.add_assoc,BitVec.add_assoc];rfl
  have q := single26Yes (s:=op23 t) code h.pc26 h.live h.tested
    (by rw [jump];exact e.codeValid 245 (by decide))
  exact ⟨(single23 code h.pc h.live).trans q,jump,h.live,h.sp,code,h.stable.stack e⟩

end Quic.Random.X86_64
