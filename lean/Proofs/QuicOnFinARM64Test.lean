import Proofs.QuicOnFinARM64Bytes
import Expected.QuicOnFinARM64Exit
namespace Quic.OnFin.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


variable {delta : Address}


theorem equalFlag (x y : Address) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds, AddWithCarry64, ← BitVec.toNat_inj]
  have := x.isLt
  have := y.isLt
  omega

def testLog (base sp : Address) := prefixLog base sp ++
  [⟨base+32,4,[]⟩,⟨base+36,4,[]⟩,⟨base+40,4,[]⟩,⟨base+44,4,[]⟩]

def tested (base : Address) (s : State) (off : Address) : State :=
  {op10 (op9 (op8 (start base s))) with pc := base+off}

theorem test (e : Entry os base s) :
    Path base s (testLog base s.sp)
      (tested base s (if Quic.OnFin.length (pointers base s) = 32 then 48 else 176)) := by
  let z8 := start base s
  have pc8 : z8.pc = base+32 := by
    change base+28+4 = _
    rw [BitVec.add_assoc];rfl
  have code := saveImage e 6 (by decide)
  have p8 := one (s:=z8) (k:=8) code (by decide) pc8 e.live dec8
    (op8_eq _ z8)
  let z9 := op8 z8
  have pc9 : z9.pc = base+36 := by
    change z8.pc+4 = _
    rw [pc8,BitVec.add_assoc];rfl
  have p9 := one (s:=z9) (k:=9) code (by decide) pc9 e.live dec9
    (op9_eq _ z9)
  let z10 := op9 z9
  have pc10 : z10.pc = base+40 := by
    change z9.pc+4 = _
    rw [pc9,BitVec.add_assoc];rfl
  have p10 := one (s:=z10) (k:=10) code (by decide) pc10 e.live dec10
    (op10_eq _ z10)
  let z11 := op10 z10
  have pc11 : z11.pc = base+44 := by
    change z10.pc+4 = _
    rw [pc10,BitVec.add_assoc];rfl
  have p11 := one (s:=z11) (k:=11) code (by decide) pc11 e.live dec11
    (op11_eq _ z11)
  have flag : ConditionHolds .NE z11.pstate =
      decide (Quic.OnFin.length (pointers base s) ≠ 32) := by
    change (!ConditionHolds .EQ (AddWithCarry64 (reg s 1-reg s 0) (~~~32#64) true).2) = _
    rw [equalFlag]
    apply Bool.eq_iff_iff.mpr
    simp [Quic.OnFin.length,pointers,← BitVec.toNat_inj]
  have eq : op11 z11 =
      tested base s (if Quic.OnFin.length (pointers base s) = 32 then 48 else 176) := by
    by_cases h : Quic.OnFin.length (pointers base s) = 32
    · simp only [op11,flag,h,ne_eq,not_true,decide_false,Bool.false_eq_true,if_false,if_true]
      rw [pc11,BitVec.add_assoc];rfl
    · simp only [op11,flag,decide_eq_true h,if_true,if_neg h]
      rw [pc11,BitVec.add_assoc];rfl
  rw [eq] at p11
  exact (prefixPath e).trans (p8.trans (p9.trans (p10.trans p11)))

theorem testedSP (base : Address) (s : State) (off : Address) :
    (tested base s off).sp = work s := by
  change s.sp-96-80 = _
  rw [BitVec.sub_sub];rfl

def finishLog (base : Address) (s : State) :=
  [⟨base+180,4,[]⟩] ++ restoreLog base (stack s)

theorem finish (e : Entry os base s) (pc : t.pc = base+180) (live : t.status = .Running)
    (sp : t.sp = work s) (st : Stable s t.mem)
    (answer : reg t 0 = status (pointers base s) (count s) s.mem.read8)
    (frame : ∀ a, stackFree s a → t.mem.cells a = s.mem.cells a) :
    ∃ v, Path base t (finishLog base s) v ∧ Exit base s v := by
  have p := one (k:=45) (s:=t) (st.code e) (by decide) pc live dec45 (op45_eq _ _)
  have w : Written base s (op45 t) := by
    refine ⟨?_,live,?_,st⟩
    · change t.pc+4 = _
      rw [pc,BitVec.add_assoc];rfl
    · change t.sp+80 = _
      rw [sp,work,stack];bv_omega
  obtain ⟨v,path,mem,sp',pc',live',out,nv⟩ := restorePath e w
  have h : v.mem = t.mem := mem
  refine ⟨v,p.trans path,sp',pc',live',out.trans answer,nv,?_,?_,?_⟩
  · intro a ha
    simp only [h,Memory.read8,frame a (e.off.mpr ha)]
  · rw [h];exact st.keep.perm
  · rw [h];exact frame

def rejectLog (base : Address) (s : State) :=
  testLog base s.sp ++ [⟨base+176,4,[]⟩] ++ finishLog base s

theorem reject (e : Entry os base s) (bad : Quic.OnFin.length (pointers base s) ≠ 32) :
    ∃ v, Path base s (rejectLog base s) v ∧ Exit base s v := by
  have path := test e
  rw [if_neg bad] at path
  let t := tested base s 176
  have p := one (k:=44) (s:=t) (saveImage e 6 (by decide)) (by decide) rfl e.live dec44 (op44_eq _ _)
  have pc : (op44 t).pc = base+180 := by
    change base+176+4 = _
    rw [BitVec.add_assoc];rfl
  have st : Stable s (op44 t).mem := ⟨(prefixPath e).keeps,fun _ _ => rfl⟩
  have answer : reg (op44 t) 0 = status (pointers base s) (count s) s.mem.read8 := by
    rw [badLength _ _ _ bad];rfl
  obtain ⟨v,last,out⟩ := finish e pc e.live (testedSP base s 176) st answer (fun _ => offSaves e)
  exact ⟨v,(path.trans p).trans last,out⟩

end Quic.OnFin.ARM64
