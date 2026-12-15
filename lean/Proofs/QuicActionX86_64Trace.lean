import Proofs.QuicActionX86_64Decode

noncomputable section
namespace Quic.Action.X86_64

open Quic.Baseline Quic.Put24.Contract Registered
set_option linter.unusedSimpArgs false

def ordinary (base : Address) (i w : Nat) : InstructionEvent :=
  ⟨address base i, w, none, none⟩
def readAt (base : Address) (i w : Nat) (ptr : Address) : InstructionEvent :=
  ⟨address base i, w, some (ptr, 8), none⟩
def writeAt (base : Address) (i w : Nat) (ptr : Address) : InstructionEvent :=
  ⟨address base i, w, none, some (ptr, 8)⟩

def payloadWords (k : Registered.Public) : Nat := (k.requested - 16) / 8
theorem payloadLength {p : Profile} {k : Registered.Public} (g : Geometry p imageX86 k) :
    8 * payloadWords k = k.requested - 16 := by
  have h : k.requested % 8 = 0 := g.admitted.2.2.2
  unfold payloadWords
  omega

def loopTrace (base pointer : Address) : Nat → List InstructionEvent
  | 0 => []
  | n + 1 => [writeAt base 51 7 pointer, ordinary base 58 4, ordinary base 62 4, ordinary base 66 2] ++
      loopTrace base (address pointer 8) n

def beginTrace (k : Registered.Public) : List InstructionEvent :=
  [readAt k.entry 0 4 (address k.actions 16),
   readAt k.entry 4 3 k.actions,
   ordinary k.entry 7 4,
   ordinary k.entry 11 3,
   readAt k.entry 14 4 (address k.request 8),
   ordinary k.entry 18 3,
   ordinary k.entry 21 2]

def headTrace (k : Registered.Public) : List InstructionEvent :=
  [readAt k.entry 23 3 k.request,
   ordinary k.entry 26 4,
   writeAt k.entry 30 3 (address k.actions k.actionOffset),
   writeAt k.entry 33 4 (address k.actions (k.actionOffset + 8)),
   ordinary k.entry 37 4,
   ordinary k.entry 41 4,
   ordinary k.entry 45 4,
   ordinary k.entry 49 2]

def tailTrace (k : Registered.Public) : List InstructionEvent :=
  [writeAt k.entry 68 4 (address k.actions 16),
   writeAt k.entry 72 3 k.output,
   ordinary k.entry 75 2,
   readAt k.entry 77 1 k.stack]

def shortTrace (k : Registered.Public) : List InstructionEvent :=
  [ordinary k.entry 78 5,
   readAt k.entry 83 1 k.stack]

def traceAt (k : Registered.Public) : List InstructionEvent :=
  beginTrace k ++ (if k.fits then headTrace k ++
    loopTrace k.entry (address k.actions (k.actionOffset + 16)) (payloadWords k) ++ tailTrace k
  else shortTrace k)

theorem loopLength (base pointer : Address) (n : Nat) :
    (loopTrace base pointer n).length = 4*n := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih => simp [loopTrace, ih]; omega

theorem loopReads (base pointer : Address) (n : Nat) : reads (loopTrace base pointer n) = [] := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih => exact ih (address pointer 8)

theorem loopWrites (base pointer : Address) (n : Nat) :
    writes (loopTrace base pointer n) = (List.range n).map (fun j => (address pointer (8*j), 8)) := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih =>
    rw [loopTrace, List.range_succ_eq_map]
    change (pointer, 8) :: writes (loopTrace base (address pointer 8) n) =
      (List.range n |>.map Nat.succ |> List.cons 0).map _
    rw [ih, List.map_cons, List.map_map, address0]
    congr 1
    apply List.map_congr_left
    intro j _
    simp [Function.comp_def, address_assoc, Nat.mul_succ, Nat.add_comm]

theorem traceReads (os : OS) (k : Registered.Public) : reads (traceAt k) = expectedReads os.profile k := by
  have lr := loopReads k.entry (address k.actions (k.actionOffset + 16)) (payloadWords k)
  unfold reads at lr
  cases os <;> by_cases fit : k.fits <;>
    simp [traceAt, fit, beginTrace, headTrace, tailTrace, shortTrace, reads, ordinary, readAt, writeAt,
      expectedReads, OS.profile, Profile.stack, lr, List.append_assoc]

theorem payloadDivision (os : OS) {k : Registered.Public} (g : Geometry os.profile imageX86 k) :
    k.requested / 8 = payloadWords k + 2 := by
  have length := payloadLength g
  have min : 16 ≤ k.requested := g.admitted.2.2.1
  omega

theorem traceWrites (os : OS) {k : Registered.Public} (g : Geometry os.profile imageX86 k) :
    writes (traceAt k) = expectedWrites k := by
  by_cases fit : k.fits
  · have lw := loopWrites k.entry (address k.actions (k.actionOffset + 16)) (payloadWords k)
    unfold writes at lw
    simp only [traceAt, if_pos fit, expectedWrites, writes, List.filterMap_append,
      beginTrace, headTrace, tailTrace, readAt, writeAt, ordinary, List.filterMap_cons, List.filterMap_nil,
      InstructionEvent.write, Option.elim, List.nil_append, lw, List.cons_append]
    rw [payloadDivision os g, show payloadWords k + 2 = (payloadWords k + 1) + 1 by omega]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg (fun xs => (address k.actions k.actionOffset, 8) :: (address k.actions (k.actionOffset + 8), 8) :: (xs ++ [(address k.actions 16, 8), (k.output, 8)])) ?_
    apply List.map_congr_left
    intro j _
    simp [Function.comp_def, address_assoc, Nat.mul_succ]
    apply congrArg (address k.actions)
    omega
  · simp [traceAt, expectedWrites, fit, beginTrace, shortTrace, writes, readAt, ordinary]

theorem traceBound (os : OS) {k : Registered.Public} (g : Geometry os.profile imageX86 k) :
    (traceAt k).length ≤ if k.fits then 19 + 4 * (k.requested / 8 - 2) else 9 := by
  by_cases fit : k.fits <;>
    simp [traceAt, fit, payloadDivision os g, beginTrace, headTrace, tailTrace,
      shortTrace, loopLength] <;> omega

end Quic.Action.X86_64
