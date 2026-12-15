import Expected.QuicTPIntX86_64Path

namespace Quic.TPInt.X86_64
open X86
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

private abbrev Until (base ret : Val) := Prefix (advance base) (fun u => u.rip = ret)
variable {base ret : Val} {s t : Cpu}

private theorem inside {α : Type} {i : α} (bytes : List UInt8) (d : List UInt8 → Option α)
    (empty : d [] = none) (valid : d (bytes.drop n) = some i)
    (bound : bytes.length ≤ k) : n < k := by
  apply Classical.byContradiction
  intro h
  rw [List.drop_eq_nil_of_le (by omega), empty] at valid
  contradiction

private theorem localPath (apart : Away base ret) (run : Fetched base s es t) : Until base ret s t := by
  induction run with
  | done => exact .done _
  | @next s t i rest ok fetched tail ih =>
    have h : (s.rip - base).toNat < 318 :=
      inside (memoryImage base s.mem) decode (by decide +kernel) fetched (by
        simp only [memoryImage,List.length_map,List.length_range]; decide +kernel)
    refine .next (fun eq => (Nat.not_lt.mpr apart.1) (eq ▸ h)) ?_ ih
    simp only [advance, h, fetched]
    rfl

private theorem widthPath {n : Nat} (away : Away base ret)
    (ran : widthRun (widthBase base) n s = some (t,tr)) : Until base ret s t := by
  induction n generalizing s tr with
  | zero =>
    have eq : s = t := congrArg Prod.fst (Option.some.inj ran)
    subst t
    exact .done _
  | succ n ih =>
    simp only [widthRun] at ran
    split at ran
    · contradiction
    cases fetched : widthFetch (widthBase base) s with
    | none => simp [fetched] at ran
    | some i =>
      cases next : widthRun (widthBase base) n (step i s) with
      | none => simp [fetched,next] at ran
      | some pair =>
        obtain ⟨u,es⟩ := pair
        simp [fetched,next] at ran
        obtain ⟨rfl,rfl⟩ := ran
        have h : (s.rip - widthBase base).toNat < 64 :=
          inside (widthImage (widthBase base) s.mem) Quic.Vlen.X86_64.decode rfl fetched
            (by simp only [widthImage,List.length_map,List.length_range]; decide +kernel)
        have disj : ¬ (s.rip - base).toNat < 318 := by
          unfold widthBase at h

          bv_omega
        refine .next (fun eq => (Nat.not_lt.mpr away.2.1) (eq ▸ h)) ?_ (ih next)
        simp only [advance, disj, h, fetched]
        rfl

private theorem writerPath {n : Nat} (away : Away base ret)
    (ran : Quic.Vput.X86_64.run (writerBase base) n s = some (t,tr)) : Until base ret s t := by
  induction n generalizing s tr with
  | zero =>
    have eq : s = t := congrArg Prod.fst (Option.some.inj ran)
    subst t
    exact .done _
  | succ n ih =>
    simp only [Quic.Vput.X86_64.run] at ran
    split at ran
    · contradiction
    cases fetched : Quic.Vput.X86_64.fetch (writerBase base) s with
    | none => simp [fetched] at ran
    | some i =>
      cases next : Quic.Vput.X86_64.run (writerBase base) n (step i s) with
      | none => simp [fetched,next] at ran
      | some pair =>
        obtain ⟨u,es⟩ := pair
        simp [fetched,next] at ran
        obtain ⟨rfl,rfl⟩ := ran
        have h : (s.rip - writerBase base).toNat < 128 :=
          inside (Quic.Vput.X86_64.memoryImage (writerBase base) s.mem) Quic.Vput.X86_64.decode rfl fetched
            (by simp only [Quic.Vput.X86_64.memoryImage,List.length_map,List.length_range]; decide +kernel)
        have disj : ¬ (s.rip - base).toNat < 318 ∧ ¬ (s.rip - widthBase base).toNat < 64 := by
          unfold writerBase at h
          unfold widthBase
          constructor <;> bv_omega
        refine .next (fun eq => (Nat.not_lt.mpr away.2.2) (eq ▸ h)) ?_ (ih next)
        simp only [advance, disj.1, disj.2, fetched]
        rfl

private theorem stagePath (away : Away base ret) (run : StageRun base i s t n) : Until base ret s t := by
  obtain ⟨a,b,c,d,es,bridge,_,setup,_,leaf,post,copy⟩ := run.execution
  exact (localPath away bridge).trans ((localPath away setup).trans
    ((writerPath away leaf).trans ((localPath away post).trans (localPath away copy))))

private theorem finishPath (away : Away base ret) (run : FinishRun base s t n) : Until base ret s t := by
  obtain ⟨g,gate,finish⟩ := run.steps
  refine (localPath away gate).trans ?_
  split at finish
  · subst t
    exact .done _
  · obtain ⟨c,d,a,b,e⟩ := finish
    exact (localPath away a).trans ((localPath away b).trans (localPath away e))

theorem firstReturn (away : Away base (s.mem.readSize .q s.regs.rsp)) (run : CallRun base s t wire)
    (pc : t.rip = s.mem.readSize .q s.regs.rsp) : Returned base s t := by
  obtain ⟨p,a,b,z,f,hi,hv,_,_,_,_,_,_,_,pr,r0,r1,r2,_,fin,exit⟩ := run.execution
  obtain ⟨i,tr,pre,_,leaf⟩ := pr.steps
  have p0 := (localPath away pre).trans (widthPath away leaf)
  have p1 := (stagePath away r0).trans ((stagePath away r1).trans (stagePath away r2))
  exact ⟨p0.trans (p1.trans ((finishPath away fin).trans (localPath away exit))),pc⟩

end Quic.TPInt.X86_64
