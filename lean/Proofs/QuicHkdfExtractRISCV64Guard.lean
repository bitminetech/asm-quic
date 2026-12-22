import Proofs.QuicHkdfExtractRISCV64Child
namespace Quic.HkdfExtract.RISCV64.ABI
open Crypto.RISCV64
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
open Quic.TlsHash.RISCV64.Native (Scope)
local notation "Hop" => Crypto.HMACSHA256.RISCV64.Op

set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
set_option linter.unusedSimpArgs false

variable {q : Scope} {base : Addr} {s t : CPU} {xs : List (List Access)} {r : Reg}


def noWrite (op : Hop) (r : Reg) : Bool :=
  match op with
  | .scalar ins => ins.op.destination != some r
  | .sub d .. | .jal d .. | .lui d .. => d != r

def localOK (d : Addr) (body : Routine) (r : Reg) : Bool :=
  let i := (d - BitVec.ofInt 64 body.offset).toNat
  if i < body.image.size then
    match Crypto.HMACSHA256.RISCV64.decodeAt body i with
    | some op => noWrite op r
    | none => true
  else true

def guardAt (d : Addr) (r : Reg) : Bool :=
  localBodies.all (fun b => localOK d b r) &&
    let i := (d - BitVec.ofInt 64 sha256Offset).toNat
    if i ≤ codeEnd then
      match Crypto.RISCV64.decodeAt i with
      | some instr => instr.op.destination != some r
      | none => true
    else true

def check (base : Addr) (r : Reg) : List Access → Bool
  | .fetch pc _ :: _ => guardAt (pc-base) r
  | _ => false

def Good (base : Addr) (r : Reg) (xs : List (List Access)) := xs.all (check base r) = true

theorem relative (pc base d : Addr) : pc - (base+d) = pc-base-d := by bv_omega

theorem stable (op : Hop) (cpu : CPU) (nr : r ≠ 0#5) (ok : noWrite op r = true) :
    (op.step cpu).reg r = cpu.reg r := by
  cases op with
  | scalar i => exact i.reg_unchanged _ _ (by simpa [noWrite] using ok)
  | sub d a b c | lui d _ =>
    have nd : d ≠ r := by simpa [noWrite] using ok
    simp [Crypto.HMACSHA256.RISCV64.Op.step,nr,Ne.symm nd,reg_put,reg_advance]

  | jal d a =>
    have nd : d ≠ r := by simpa [noWrite] using ok
    change (cpu.put d (cpu.pc+4#64)).reg r = _
    simp [reg_put,nr,Ne.symm nd]

theorem step {event : List Access} (loaded : Loaded q base s) (nr : r ≠ 0#5)
    (h : ProgramStep base s event t) (safe : check base r event = true) :
    t.reg r = s.reg r := by
  cases h with
  | @hmac b _ op member linked allowed =>
    have ok : guardAt (s.pc-base) r = true := safe
    have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 b member
    have dec := linked_fetch_bytes b base s op linked
    have lt : (s.pc - routineAddress base b).toNat < b.image.size := by
      apply Classical.byContradiction
      intro hn
      simp only [Crypto.HMACSHA256.Routine.fetch,guard,if_neg hn] at linked
      contradiction
    have found := dec.1
    rw [routineAddress,relative] at found lt
    apply stable op s nr
    simpa only [localOK,if_pos lt,found] using valid
  | @sha _ _ _ ret checked =>
    rw [← loaded.code] at checked
    cases decoded : fetched q.code s with
    | none => simp [checkedStep,decoded] at checked
    | some i =>
      by_cases perms : (i.observations s).all (Access.permitted s.mem) = true
      · simp only [checkedStep, decoded, perms, if_true, Option.some.injEq, Prod.mk.injEq] at checked
        obtain ⟨rfl,rfl,_⟩ := checked
        have legacy := (fetch_loaded q.code s loaded.sha).symm.trans decoded
        have le := (Crypto.RISCV64.decodeAt_range legacy).2
        have fit : (s.pc-q.code).toNat ≤ codeEnd := by omega
        rw [loaded.code,shaAddress,relative] at legacy fit
        have ok : guardAt (s.pc-base) r = true := safe
        have test := (Bool.and_eq_true_iff.mp ok).2
        apply i.reg_unchanged
        simpa only [if_pos fit,legacy,bne_iff_ne] using test
      · simp [checkedStep,decoded,perms] at checked

theorem preserved (loaded : Loaded q base s) (nr : r ≠ 0#5)
    (run : ProgramExecution base s xs t) (good : Good base r xs) : t.reg r = s.reg r := by
  induction run with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp (show (_ && _) = true from good)
    exact (ih (loaded.next h) tail).trans (step loaded nr h head)

end Quic.HkdfExtract.RISCV64.ABI
