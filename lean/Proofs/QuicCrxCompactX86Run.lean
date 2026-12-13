import Proofs.QuicCrxCompactX86Footprint
import Proofs.QuicCrxCompactX86Outside

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline Quic.Reference.CrxCompact
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

def returnPath (s : State) : ReturnPath :=
  if status (inputState s) = 2 then .malformed
  else if status (inputState s) = 1 then .shortage else .success

theorem returnPathStatus (s : State) :
    (returnPath s).status = BitVec.ofNat 64 (status (inputState s)) := by
  rcases statusCases (inputState s) with h | h | h <;> simp [returnPath, h, ReturnPath.status]

theorem noCompactSite (s : State) (skip : validationSite (inputState s) ≠ 175) :
    validationSite (inputState s) = rows[(returnPath s).first].1 := by
  have h : status (inputState s) = 0 → (inputState s).taken = 0 := by
    intro good
    by_cases nz : (inputState s).taken = 0
    · exact nz
    · exact False.elim (skip (by simp [validationSite, good, nz]))
  rcases statusCases (inputState s) with bad | room | good
  · have path : returnPath s = .malformed := by simp [returnPath, bad]
    have site : validationSite (inputState s) = 324 := by simp [validationSite, bad]
    exact site.trans ((congrArg (fun p : ReturnPath => rows[p.first].1) path).symm)
  · have path : returnPath s = .shortage := by simp [returnPath, room]
    have site : validationSite (inputState s) = 318 := by simp [validationSite, room]
    exact site.trans ((congrArg (fun p : ReturnPath => rows[p.first].1) path).symm)
  · have path : returnPath s = .success := by simp [returnPath, good]
    have site : validationSite (inputState s) = 330 := by simp [validationSite, good, h good]
    exact site.trans ((congrArg (fun p : ReturnPath => rows[p.first].1) path).symm)

theorem compactSite (s : State) (go : validationSite (inputState s) = 175) : Writing s := by
  rcases statusCases (inputState s) with bad | room | good
  · simp [validationSite, bad] at go
  · simp [validationSite, room] at go
  · refine ⟨good, fun h => ?_⟩
    simp [validationSite, good, h] at go

def copyLen (s : State) : Nat :=
  endOf (inputState s).ranges - (inputTaken s).toNat

theorem compactParams {s : State} (small : inputCount s ≤ 4) (writing : Writing s) :
    0 < inputCount s ∧
    0 < (inputTaken s).toNat ∧
    (inputTaken s).toNat + copyLen s ≤ capacity ∧
    endOf (inputState s).ranges = (inputTaken s).toNat + copyLen s := by
  have pos : 0 < (inputTaken s).toNat := Nat.pos_of_ne_zero writing.2
  obtain ⟨first, tail, ranges, _, _, before, room, _⟩ := nonzeroStateValid writing.1 pos
  have shape := decodeRanges s.cpu.mem.read s.cpu.regs.rdi s.cpu.regs.rsi (inputCount s) rfl small
  change (inputState s).ranges = _ at shape
  have countPos : 0 < inputCount s := by
    by_cases z : inputCount s = 0
    · rw [z, rangeSeries, ranges] at shape
      contradiction
    · exact Nat.pos_of_ne_zero z
  change (inputTaken s).toNat ≤ endOf (inputState s).ranges at before
  have len := Nat.add_sub_of_le before
  change (inputTaken s).toNat + copyLen s = endOf (inputState s).ranges at len
  exact ⟨countPos, pos, len ▸ room, len.symm⟩

def checkedTrace {p : Quic.Put24.Contract.Profile} (l : Load p) (s : State) : List Observation :=
  let k := key l s
  validationTrace l s ++
    (if validationSite (inputState s) = 175 then
      compactTrace k s.cpu.mem.read (inputOrigin s) (inputTaken s) (inputCount s-1) (copyLen s)
    else []) ++ returnTrace k.entry k.stack (returnPath s)

structure CheckedResult (os : OS) {l : Load os.profile} (s t : State) : Prop where
  complete : (machine os).complete l t
  abi : (machine os).abi l s t
  status : t.cpu.regs.rax = BitVec.ofNat 64 (status (inputState s))
  unchanged : validationSite (inputState s) ≠ 175 → t.cpu.mem = s.cpu.mem
  compacted : validationSite (inputState s) = 175 →
    t.cpu.mem.read = rewriteView (key l s).space (inputTaken s) (inputCount s-1)
      (compactIntermediate (key l s) s.cpu.mem.read (inputOrigin s) (inputTaken s) (copyLen s))

private theorem finish {os : OS} {l : Load os.profile} {s u : State} {trace : List Observation}
    (entry : Entered (machine os) l s) (path : ReturnPath)
    (pre : Chain ((machine os).step l) s trace u) (safe : BodyTrace os l s trace)
    (frameU : frame s u) (live : u.cpu.ms = none) (image : Image l.actualEntry u)
    (pc : u.cpu.rip = offset l.actualEntry rows[path.first].1)
    (stack : ∀ i < 8, u.cpu.mem.read (offset s.cpu.regs.rsp i) = s.cpu.mem.read (offset s.cpu.regs.rsp i)) :
    ∃ t, Chain ((machine os).step l) s (trace ++ returnTrace l.actualEntry (key l s).stack path) t ∧
      (machine os).complete l t ∧ (machine os).abi l s t ∧
      t.cpu.regs.rax = path.status ∧ t.cpu.mem = u.cpu.mem := by
  have sameSp : u.cpu.regs.rsp = s.cpu.regs.rsp := chainStack pre (fun o mem => (safe o mem).2)
  have link : u.cpu.mem.readSize .q u.cpu.regs.rsp = resume l := by
    rw [sameSp, ← readWordLayout, wordCongr stack, readWordLayout]
    exact entry.1.link
  obtain ⟨t, ret, done, abi, code, mem⟩ := returnStep path entry live image pc link
  rw [sameSp] at ret
  exact ⟨t, chainAppend pre ret, done, ⟨abi.1, abi.2.1,
    abi.2.2.1.trans (congrArg (fun sp => offset sp 8) sameSp),
    frameTrans frameU abi.2.2.2⟩, code, mem⟩

theorem checkedRun {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (count : inputCount s ≤ 4) :
    ∃ t, Chain ((machine os).step l) s (checkedTrace l s) t ∧ CheckedResult os (l := l) s t := by
  obtain ⟨a, validate, ready⟩ := preparedRun entry count
  have vSafe := validationBody entry count
  let k := key l s
  by_cases go : validationSite (inputState s) = 175
  · have writing := compactSite s go
    obtain ⟨cnt, pos, room, len⟩ := compactParams count writing
    let n := inputCount s-1
    have nCount : inputCount s = n+1 := by unfold n; omega
    have nLt : n < inputCount s := by omega
    have small : n ≤ 3 := by omega
    obtain ⟨b, compact, bpc, bmem, bl, bi, bf⟩ :=
      compactRun entry ready go n (copyLen s) nCount small pos room len
    have safe := compactBody entry writing count n nLt (copyLen s) (movedExact writing) room
    have retPath : returnPath s = .success := by simp [returnPath, writing.1]
    have geom : Geometry os.profile (linkedImage os.profile) k := entry.2.1
    let r := stackLoan os.profile k
    have member : r ∈ reads os.profile (linkedImage os.profile) k := by simp [r, reads]
    have rsize : r.size = 8 := by cases os <;> rfl
    have stack (i : Nat) (hi : i < 8) :
        b.cpu.mem.read (offset s.cpu.regs.rsp i) = s.cpu.mem.read (offset s.cpu.regs.rsp i) := by
      have within : r.Contains (offset s.cpu.regs.rsp i) :=
        fitContains (offsetFits r (geom.readValid r member) i 1 (by rw [rsize]; omega) (by decide) .read)
      have noSpace : ¬ (spaceLoan k).Contains (offset s.cpu.regs.rsp i) := fun conflict =>
        geom.spaceReadSeparate r member _ conflict within
      have noBlock : ¬ (blockLoan k).Contains (offset s.cpu.regs.rsp i) := fun conflict =>
        geom.blockReadSeparate r member _ conflict within
      rw [bmem]
      exact compactOutside (os := os) geom noSpace noBlock _ _ _ n _ (by omega) (by omega)
    obtain ⟨t, run, done, abi, status, mem⟩ :=
      finish entry .success (chainAppend validate compact) (bodyAppend.mpr ⟨vSafe, safe⟩)
        bf bl bi bpc stack
    exact ⟨t, by simpa only [checkedTrace, if_pos go, retPath] using run,
      ⟨done, abi, status.trans ((congrArg ReturnPath.status retPath).symm.trans (returnPathStatus s)), fun skip => False.elim (skip go),
        fun _ => (congrArg Mem.read mem).trans bmem⟩⟩
  · have retPC := ready.pc.trans (congrArg (offset l.actualEntry) (noCompactSite s go))
    obtain ⟨t, run, done, abi, status, mem⟩ :=
      finish entry (returnPath s) validate vSafe ready.frame ready.live
        (frameImage entry.1.image ready.mem ready.frame) retPC (by intro i hi; rw [ready.mem])
    exact ⟨t, by simpa only [checkedTrace, if_neg go, List.append_nil] using run,
      ⟨done, abi, status.trans (returnPathStatus s), fun _ => mem.trans ready.mem,
        fun h => False.elim (go h)⟩⟩

end Quic.CrxCompact.X86_64
