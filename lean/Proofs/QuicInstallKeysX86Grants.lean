import Proofs.QuicInstallKeysX86Resident
import Proofs.QuicInstallKeysX86Bridge
namespace Quic.InstallKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InstallKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS} {k : Direction} {done : List UInt8}


private theorem readNBit (m : Mem) (a : Val) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) (word : 8 * byte + i < 64) :
    (m.readN a n).getLsbD (8 * byte + i) =
      (m.read (a + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing a byte with
  | zero => omega
  | succ n ih =>
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases byte with
    | zero => simp [bit, show i < 64 by omega]
    | succ byte =>
      have ge : ¬8 * (byte + 1) + i < 8 := by omega
      have sub : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
      simp only [word, decide_true, ge, decide_false, Bool.not_false, Bool.true_and, sub,
        BitVec.getLsbD_of_ge (m.read a) _ (by omega : 8 ≤ 8 * (byte + 1) + i), Bool.or_false]
      rw [ih _ _ (by omega) (by omega), BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 byte]

theorem wordRead (m : Mem) (p : Val) : m.readSize .q p = Quic.CrxTouches.Registered.read64 m.read p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : 8 * (i / 8) + i % 8 = i := by omega
  have b : i / 8 < 8 := by omega
  change (m.readN p 8).getLsbD i = _
  rw [← h, readNBit _ _ _ _ _ b (by omega) (by omega), h]
  unfold Quic.CrxTouches.Registered.read64
  simp only [show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons, List.foldl_nil]
  simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have bands : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨
      (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨
      (48 ≤ i ∧ i < 56) ∨ 56 ≤ i := by omega
  rcases bands with small | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ |
      ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | lo <;>
    (simp (disch := omega) only [decide_eq_true, decide_eq_false, BitVec.getLsbD_of_ge,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]
     congr 1
     all_goals first | omega | (rw [show i/8 = 0 by omega]; simp) | (congr 3; omega))


theorem Ready.entry (r : Ready base s t k done) (e : Entry base s) (g : Grants os base s)
    (atPos : 272 + done.length = k.start) :
    Quic.DeriveKeys.X86_64.Entry (childPC base) t ∧ Quic.DeriveKeys.X86_64.Grants os (childPC base) t := by
  have fit : k.start ≤ 320 := by cases k <;> decide
  have len : done.length ≤ 96 := by omega
  obtain ⟨image,rights⟩ := g.loaded t (r.cell e len) r.sp k r.params
  have lo : t.regs.rsp.toNat = s.regs.rsp.toNat-96 := by
    rw [r.sp];exact slotNat e (by decide)
  have room := e.stackLower
  have upper := e.stackUpper
  have far (a : Val) (outside' : stackFree s a) : Quic.DeriveKeys.X86_64.stackFree t a := by
    unfold Quic.DeriveKeys.X86_64.stackFree
    unfold stackFree at outside'
    unfold outside at *
    omega
  refine ⟨⟨r.pc,r.live,r.df,g.extent,image,?_,g.codeValid,?_,by omega,by omega,?_,?_,?_,?_,
    g.expandValid⟩,rights⟩
  · intro i hi
    have sep := g.codeFree i hi
    refine ⟨far _ sep.1,?_⟩
    rw [r.addr]
    exact fun w => sep.2 (.inr (e.inputs.part k w))
  · rw [r.ret]
    cases k
    · exact e.codeValid 66 (by decide)
    · exact e.codeValid 83 (by decide)
  · have := e.stackAlign
    omega
  · exact fun a h => e.stackValid a (fun free => h (far _ free))
  · rw [r.low,r.params]
    exact e.inputs.call (by decide) _ _
  · rw [r.params]
    exact r.progress.labels e.inputs len e.labels k

theorem Ready.visible {x y : Cpu} {other} (r : Ready base s t k done)
    (q : Ready base x y k other) (pub : Public s x) :
    Quic.DeriveKeys.X86_64.Public t y := by
  obtain ⟨sp,i,l,h,c,_,v⟩ := pub
  have same : pointers base s = pointers base x := by simp only [pointers,c,i,l,h]
  rw [wordRead,wordRead] at v
  have roleEq : role (pointers base s) s.mem.read = role (pointers base x) x.mem.read := v
  have params := r.params
  unfold args at params
  rw [roleEq,same] at params
  have eq := params.trans q.params.symm
  refine ⟨?_,congrArg Quic.DeriveKeys.Args.secret eq,congrArg Quic.DeriveKeys.Args.dst eq,
    r.ret.trans q.ret.symm⟩
  rw [r.sp,q.sp,spillAddress,spillAddress,sp]

def more (base : Val) (s : Cpu) := next (pointers base s) s.mem.read

theorem Ready.finish (r : Ready base s t k done) (e : Entry base s)
    (atPos : 272 + done.length = k.start) {log}
    (run : Quic.DeriveKeys.X86_64.RunTo os (childPC base) t u log) (df : u.flags.df = false) :
    Returned base s u k (more base s done k) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live,pc,sp,ret,regs,post⟩ := run
  rw [r.addr] at ret
  rw [r.low,r.params] at post
  have space : u.regs.r12 = t.regs.r12 := congrArg (fun v => v.2.2.1) regs
  have safe (n : Nat) (fit : n ≤ 11) :
      u.mem.readSize .q (spillAddress s n) = t.mem.readSize .q (spillAddress s n) := by
    apply read_word_unchanged
    intro j hj
    have loc := slotByte e (n:=n) (by omega) hj
    have room := e.stackLower
    apply post.frame
    · unfold within
      rw [bottomNat e]
      omega
    · rw [Quic.DeriveKeys.length]
      intro bad
      apply e.inputs.out.apart _ (e.inputs.part k bad)
      unfold within
      rw [bottomNat e]
      omega
  refine ⟨⟨live,df,⟨fun i hi => (safe _ (by omega)).trans (r.stack.1 i hi),?_⟩,
    r.progress.append e.inputs (by decide) k atPos post⟩,⟨space.trans r.space,
    (safe _ (by decide)).trans r.tx⟩,pc.trans r.ret,?_,ret⟩
  · have eq := safe 0 (by decide)
    rw [show spillAddress s 0 = s.regs.rsp from BitVec.sub_zero _] at eq
    exact eq.trans r.stack.2
  · rw [sp,r.sp]
    change s.regs.rsp - 96 + 8 = _
    bv_omega

theorem pair {x y : Cpu} {other} (e : Entry base s) (f : Entry base x)
    (g : Grants os base s) (j : Grants os base x) (pub : Public s x)
    (r : Ready base s t k done) (q : Ready base x y k other)
    (a : 272 + done.length = k.start) (b : 272 + other.length = k.start) :
    ∃ log u v, Call os base t u log ∧ Call os base y v log ∧
      Returned base s u k (more base s done k) ∧ Returned base x v k (more base x other k) := by
  have l := r.entry e g a
  have m := q.entry f j b
  obtain ⟨log,⟨u,w,kw⟩,⟨v,z,kz⟩⟩ :=
    Quic.DeriveKeys.X86_64.equalSustained os (childPC base) t y l m (r.visible q pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e a w kw,q.finish f b z kz⟩

end Quic.InstallKeys.X86_64
