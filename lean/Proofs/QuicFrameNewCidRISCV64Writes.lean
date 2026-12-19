import Proofs.QuicFrameNewCidEdits
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Select

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

variable {m : Bytes} {v w : Address}

theorem Epilogue.keep (c : Epilogue a m s) (e : Loaded load a)
    (ok : inside a.b.arena v 8 ∨ inside a.b.answer v 8) (w : Address) :
    Spill (saveBase a.b) (saved a) (written (bytes a s) v w) := by
  apply c.spill.keep
  intro i hi
  exact wordPreserved _ _ _ _ (stack_apart e.geometry ok (save_cell e i hi).read)

theorem Epilogue.store (c : Epilogue a m s) (e : Loaded load a)
    (ok : inside a.b.arena v 8 ∨ inside a.b.answer v 8) (aligned : v.toNat % 8 = 0)
    {off : Nat} (w : Address)
    (next : CallFrame a (storeStep load.actualEntry off s (a.physical v) 8 (w.setWidth (8*8)))) :
    Epilogue a (written m v w) (storeStep load.actualEntry off s (a.physical v) 8 (w.setWidth (8*8))) := by
  have permit : canWrite a.b v 8 := ⟨by decide,aligned,
    ok.elim (fun h => .inr (.inl h)) Or.inl⟩
  obtain ⟨frame,eq⟩ := store_at e c.frame next permit (off := off) (w := w) rfl
  refine ⟨frame,?_,?_,c.sp.storeKeep⟩
  · rw [eq]; exact c.view.store v w
  · rw [eq]; exact c.keep e ok w

end Quic.FrameNewCid.RISCV64
