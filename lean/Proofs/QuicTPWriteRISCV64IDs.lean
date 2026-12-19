import Proofs.QuicTPWriteRISCV64Original

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def idsLog (b : Buffers) (x : Input) :=
  let off := (limits x ++ [12,0,15,8] ++ x.source).length
  sourceLog b (limits x).length ++ roleLog b ++
    if x.server then originalLog b off ++ copyLog b 7 (b.connection+240) (off+2) x.original.length
    else []

theorem idsLength (b : Buffers) (valid : Valid x) : (idsLog b x).length ≤ 187 := by
  have := valid.original
  unfold idsLog
  dsimp only
  split <;> simp only [List.length_append,sourceLength,copyLength,roleLog,originalLog,
    List.length_cons,List.length_nil] <;> omega

theorem Cursor.ids {m₀ : Bytes} (h : Cursor l a m (limits x) 338 s)
    (e : Loaded l a) (input : Inputs a.b m₀ x) (initial : Stable .linuxRV a.b m m₀) :
    ∃ t, Runs a (idsLog a.b x) s t ∧ Scoped .linuxRV a.b (idsLog a.b x) ∧
      Cursor l a m (reference x input.valid) 428 t := by
  obtain ⟨u,first,scope,c⟩ := h.sourceID e input initial
  obtain ⟨v,next,allowed,d⟩ := c.role e input initial
  have run := first.append next
  have safe := scope.append allowed
  rw [wire,idsLog]
  cases role : x.server <;> rw [role] at d
  · simp only [Bool.false_eq_true,if_false,List.append_nil] at *
    exact ⟨v,run,safe,d⟩
  · have len := limitsBound x
    have short := input.valid.original
    have src := input.valid.source
    simp only [if_true] at d ⊢
    obtain ⟨w,steps,localScope,header,ptr,count⟩ :=
      d.originalHeader e input initial role (by simp [src];omega)
    have readable := FromBytes.borrow (d := 240) e.geometry (initial.compose header.data.stable)
      (by omega) input.original
    have ready : Cursor l a m (limits x ++ [12,0,15,8] ++ x.source ++
        [0,UInt8.ofNat x.original.length]) (moveBase 7) w := header
    obtain ⟨t,copy,copyScope,done⟩ := ready.copyID e readable (by simp [src];omega) ptr count
    rw [List.length_append] at copy copyScope
    rw [← List.append_assoc _ [0,UInt8.ofNat x.original.length] x.original]
    exact ⟨t,run.append (steps.append copy),safe.append (localScope.append copyScope),done⟩

end Quic.TPWrite.RISCV64
