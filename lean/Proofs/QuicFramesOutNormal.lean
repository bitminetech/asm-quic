import Proofs.QuicFramesOutClosing
import Proofs.QuicFramesOutPutStage

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

open Quic.StreamFrame.Registered (Placed)

def regular (b : Buffers) := b.flags &&& 1024 = 0 ∨ b.space = 2

def closeTag (b : Buffers) : UInt8 := if b.flags &&& 1024 = 0 then 28 else 29
def closeEnd (b : Buffers) : List UInt8 := if b.flags &&& 1024 = 0 then [0,0] else [0]

theorem normalWire (normal : regular b) :
    closeWire b orig = [closeTag b] ++ VarField.error.encoded b ++ closeEnd b := by
  rw [closeWire,closeBytes,closeTag,closeEnd]
  by_cases h : b.flags &&& 1024 = 0
  · rw [if_pos h,if_pos h,if_pos h];rfl
  · rw [if_neg h,if_neg h,if_neg h,if_pos (show (readRequest b orig).space = 2 from normal.resolve_left h)]
    rfl

theorem Installed.afterTag (bank : Installed p b m t slots) (g : Geometry p b)
    {word : Word} (fields : Inputs b word) (view : Views word orig)
    (fit : b.start + 0 < 1184) (placed : Placed orig m (b.atByte 0) [closeTag b]) :
    wordAt t (b.connection+80) = b.error.toBitVec := by
  have hit := g.connectionRead (i := 80) (by decide)
  have same := sameWord g.state hit
    (fun v live => g.outsideWire fit placed v (g.stateWire v live))
  exact (bank.arenaWord g hit).trans (same.trans
    ((view _ (subvalid g.state hit)).symm.trans fields.error))

end Quic.FramesOut.Registered
