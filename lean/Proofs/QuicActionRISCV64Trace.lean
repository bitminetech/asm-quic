import Proofs.QuicActionRISCV64Decode

noncomputable section
namespace Quic.Action.RISCV64

open Quic.Baseline Quic.Put24.Contract Registered
set_option linter.unusedSimpArgs false

def ordinary (base : Address) (i w : Nat) : InstructionEvent :=
  ⟨address base i, w, none, none⟩
def readAt (base : Address) (i w : Nat) (ptr : Address) : InstructionEvent :=
  ⟨address base i, w, some (ptr, 8), none⟩
def writeAt (base : Address) (i w : Nat) (ptr : Address) : InstructionEvent :=
  ⟨address base i, w, none, some (ptr, 8)⟩

def payloadWords (k : Registered.Public) : Nat := (k.requested - 16) / 8
theorem payloadLength {p : Profile} {k : Registered.Public} (g : Geometry p image k) :
    8 * payloadWords k = k.requested - 16 := by
  have h : k.requested % 8 = 0 := g.admitted.2.2.2
  unfold payloadWords
  omega

def loopTrace (base pointer : Address) : Nat → List InstructionEvent
  | 0 => []
  | n + 1 => [writeAt base 40 4 pointer, ordinary base 44 4, ordinary base 46 2, ordinary base 48 4] ++
      loopTrace base (address pointer 8) n

def beginTrace (k : Registered.Public) : List InstructionEvent :=
  [readAt k.entry 0 4 (address k.actions 16),
   readAt k.entry 4 4 k.actions,
   ordinary k.entry 8 4,
   ordinary k.entry 12 4,
   readAt k.entry 16 4 (address k.request 8),
   ordinary k.entry 18 4]

def headTrace (k : Registered.Public) : List InstructionEvent :=
  [readAt k.entry 22 2 k.request,
   ordinary k.entry 24 4,
   writeAt k.entry 28 4 (address k.actions k.actionOffset),
   writeAt k.entry 30 2 (address k.actions (k.actionOffset + 8)),
   ordinary k.entry 32 4,
   ordinary k.entry 34 2,
   ordinary k.entry 36 4,
   ordinary k.entry 38 2]

def tailTrace (k : Registered.Public) : List InstructionEvent :=
  [writeAt k.entry 50 4 (address k.actions 16),
   writeAt k.entry 54 4 k.output,
   ordinary k.entry 58 2,
   ordinary k.entry 60 4]

def shortTrace (k : Registered.Public) : List InstructionEvent :=
  [ordinary k.entry 62 2,
   ordinary k.entry 64 4]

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

theorem traceReads (k : Registered.Public) : reads (traceAt k) = expectedReads .linuxRV k := by
  have lr := loopReads k.entry (address k.actions (k.actionOffset + 16)) (payloadWords k)
  unfold reads at lr
  by_cases fit : k.fits <;>
    simp [traceAt, fit, beginTrace, headTrace, tailTrace, shortTrace, reads, ordinary, readAt, writeAt,
      expectedReads, Profile.stack, lr, List.append_assoc]

theorem payloadDivision {k : Registered.Public} (g : Geometry .linuxRV image k) :
    k.requested / 8 = payloadWords k + 2 := by
  have length := payloadLength g
  have min : 16 ≤ k.requested := g.admitted.2.2.1
  omega

theorem traceWrites {k : Registered.Public} (g : Geometry .linuxRV image k) :
    writes (traceAt k) = expectedWrites k := by
  by_cases fit : k.fits
  · have lw := loopWrites k.entry (address k.actions (k.actionOffset + 16)) (payloadWords k)
    unfold writes at lw
    simp only [traceAt, if_pos fit, expectedWrites, writes, List.filterMap_append,
      beginTrace, headTrace, tailTrace, readAt, writeAt, ordinary, List.filterMap_cons, List.filterMap_nil,
      InstructionEvent.write, Option.elim, List.nil_append, lw, List.cons_append]
    rw [payloadDivision g, show payloadWords k + 2 = (payloadWords k + 1) + 1 by omega]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg (fun xs => (address k.actions k.actionOffset, 8) :: (address k.actions (k.actionOffset + 8), 8) :: (xs ++ [(address k.actions 16, 8), (k.output, 8)])) ?_
    apply List.map_congr_left
    intro j _
    simp [Function.comp_def, address_assoc, Nat.mul_succ]
    apply congrArg (address k.actions)
    omega
  · simp [traceAt, expectedWrites, fit, beginTrace, shortTrace, writes, readAt, ordinary]

theorem traceBound {k : Registered.Public} (g : Geometry .linuxRV image k) :
    (traceAt k).length ≤ if k.fits then 19 + 4 * (k.requested / 8 - 2) else 9 := by
  by_cases fit : k.fits <;>
    simp [traceAt, fit, payloadDivision g, beginTrace, headTrace, tailTrace,
      shortTrace, loopLength] <;> omega

end Quic.Action.RISCV64
