import Proofs.QuicFramesOutRISCV64CopyScope

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFrame.Registered (Placed)
variable {xs : List (Nat × Address)} {n : Nat}

theorem Copied.active {t : RAMMachine} {k : VarField} {off j i : Nat}
    (c : Copied l a k off s t) (act : Active l a s j i) :
    Active l a t (putBegin k+72) i :=
  ⟨c.pc,c.sp,
    (c.kept .x25 (by simp [ScratchRegister])).trans act.arena,
    (c.kept .x21 (by simp [ScratchRegister])).trans act.packet,
    (c.kept .x9 (by simp [ScratchRegister])).trans act.connection,
    (c.kept .x19 (by simp [ScratchRegister])).trans act.cursor,
    (c.kept .x20 (by simp [ScratchRegister])).trans act.limit,
    (c.kept .x23 (by simp [ScratchRegister])).trans act.report,
    (c.kept .x24 (by simp [ScratchRegister])).trans act.sprec,
    (c.kept .x18 (by simp [ScratchRegister])).trans act.space,
    (c.kept .x22 (by simp [ScratchRegister])).trans act.start⟩

def errorCopyLog (b : Buffers) (n : Nat) :=
  copyLog b .error n (VarField.error.encoded b).length

theorem transferError (e : Loaded l a)
    (res : PutResult l a m 0 (putSaved .linuxRV (a.b.atByte n) xs) .error s)
    (fit : a.b.start + n + (VarField.error.encoded a.b).length ≤ 1184) :
    ∃ t m', Path engine .linuxRV a.b (errorCopyLog a.b n) s t ∧
      Scoped .linuxRV a.b (errorCopyLog a.b n) ∧
      Active l a t 358 0 ∧
      Installed .linuxRV a.b m' (bytes a t) xs ∧
      Placed m m' (a.b.atByte n) (VarField.error.encoded a.b) ∧
      HasWord t 10 (a.b.atByte (n + (VarField.error.encoded a.b).length)) := by
  have g := e.geometry
  obtain ⟨t,run,out⟩ := copy e res fit
  obtain ⟨m',wrote,bank⟩ := res.slots.drop.drop.placed g fit out.data
  exact ⟨t,m',run.path,copyScope e _ (VarField.error.small _) fit,out.active res.active,bank,wrote,out.dst⟩

def offsetCopyLog (b : Buffers) (n : Nat) :=
  copyLog b .offset n (VarField.offset.encoded b).length

theorem transferOffset (e : Loaded l a)
    (res : PutResult l a m n (putSaved .linuxRV (a.b.atByte n) xs) .offset s)
    (fit : a.b.start + n + (VarField.offset.encoded a.b).length ≤ 1184) :
    ∃ t m', Path engine .linuxRV a.b (offsetCopyLog a.b n) s t ∧
      Scoped .linuxRV a.b (offsetCopyLog a.b n) ∧
      Active l a t 632 n ∧
      Installed .linuxRV a.b m' (bytes a t) xs ∧
      Placed m m' (a.b.atByte n) (VarField.offset.encoded a.b) ∧
      HasWord t 10 (a.b.atByte (n + (VarField.offset.encoded a.b).length)) := by
  have g := e.geometry
  obtain ⟨t,run,out⟩ := copy e res fit
  obtain ⟨m',wrote,bank⟩ := res.slots.drop.drop.placed g fit out.data
  exact ⟨t,m',run.path,copyScope e _ (VarField.offset.small _) fit,out.active res.active,bank,wrote,out.dst⟩

end Quic.FramesOut.RISCV64
