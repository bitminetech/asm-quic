import Proofs.QuicStreamTellCreditGeometry
import Proofs.QuicStreamTellSnapshot

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)

set_option maxRecDepth 50000
set_option maxHeartbeats 2200000

variable {p : Profile} {b : Buffers} {q : Request} {s : State} {v : Address}
    {m t : Bytes} {slots : List (Nat × Address)}

theorem Geometry.creditWrite (g : Geometry p b) (mem : v ∈ StreamCredit.writeAddresses (creditArgs b)) :
    inside b.state v 8 ∧ v.toNat % 8 = 0 := by
  simp only [StreamCredit.writeAddresses,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact ⟨g.streamRead (d := 336) (by decide) (by decide),g.streamAligned (d := 336) (by decide) (by decide)⟩
  · exact ⟨g.streamRead (d := 48) (by decide) (by decide),g.streamAligned (d := 48) (by decide) (by decide)⟩
  · exact ⟨g.connRead (d := 2128) (by decide) (by decide),g.connAligned (d := 2128) (by decide) (by decide)⟩
  · exact ⟨g.connRead (d := 72) (by decide) (by decide),g.connAligned (d := 72) (by decide) (by decide)⟩

theorem Geometry.creditRead (g : Geometry p b) (mem : v ∈ StreamCredit.readAddresses (creditArgs b)) :
    inside b.state v 8 ∧ v.toNat % 8 = 0 := by
  simp only [StreamCredit.readAddresses,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [StreamCredit.address,creditArgs,BitVec.add_assoc]
    exact ⟨g.metadata (d := 120) (by decide),g.tableAlignment (d := 120) (by decide) (by decide)⟩
  · simp only [StreamCredit.address,creditArgs,BitVec.add_assoc]
    exact ⟨g.metadata (d := 128) (by decide),g.tableAlignment (d := 128) (by decide) (by decide)⟩
  · exact ⟨g.streamRead (d := 48) (by decide) (by decide),g.streamAligned (d := 48) (by decide) (by decide)⟩
  · exact ⟨g.streamRead (d := 312) (by decide) (by decide),g.streamAligned (d := 312) (by decide) (by decide)⟩
  · exact ⟨g.streamRead (d := 328) (by decide) (by decide),g.streamAligned (d := 328) (by decide) (by decide)⟩
  · exact ⟨g.streamRead (d := 336) (by decide) (by decide),g.streamAligned (d := 336) (by decide) (by decide)⟩
  · exact ⟨g.connRead (d := 72) (by decide) (by decide),g.connAligned (d := 72) (by decide) (by decide)⟩
  · exact ⟨g.connRead (d := 2128) (by decide) (by decide),g.connAligned (d := 2128) (by decide) (by decide)⟩
  · exact ⟨g.connRead (d := 2144) (by decide) (by decide),g.connAligned (d := 2144) (by decide) (by decide)⟩

theorem Snapshot.creditInput (view : Snapshot b m q s) (g : Geometry p b)
    (bank : Installed p b m t slots) (read : Address → Address)
    (eq : ∀ a ∈ StreamCredit.readAddresses (creditArgs b), read a = wordAt t a) :
    StreamCredit.readState read (creditArgs b) = s.credit ∧
    StreamCredit.readWindows read (creditArgs b) = q.windows := by
  have cc : read (StreamCredit.address (creditArgs b).config StreamCredit.configConnectionOffset) =
      q.windows.connection := by
    rw [eq _ (by simp [StreamCredit.readAddresses])]
    simp only [StreamCredit.address,creditArgs,BitVec.add_assoc]
    exact (bank.metadata g (d := 120) (by decide)).trans view.windowsC
  have sc : read (StreamCredit.address (creditArgs b).config StreamCredit.configStreamOffset) =
      q.windows.stream := by
    rw [eq _ (by simp [StreamCredit.readAddresses])]
    simp only [StreamCredit.address,creditArgs,BitVec.add_assoc]
    exact (bank.metadata g (d := 128) (by decide)).trans view.windowsS
  constructor
  · unfold StreamCredit.readState
    rw [(eq (StreamCredit.address (creditArgs b).stream StreamCredit.streamDoneOffset)
        (by simp [StreamCredit.readAddresses])).trans
          ((bank.streamField g (d := 312) (by decide)).trans view.cursor),
      (eq (StreamCredit.address (creditArgs b).stream StreamCredit.streamMaxOffset)
        (by simp [StreamCredit.readAddresses])).trans
          ((bank.streamField g (d := 336) (by decide)).trans view.streamMax),
      (eq (StreamCredit.address (creditArgs b).stream StreamCredit.streamFlagsOffset)
        (by simp [StreamCredit.readAddresses])).trans
          ((bank.streamField g (d := 48) (by decide)).trans view.flag),
      (eq (StreamCredit.address (creditArgs b).stream StreamCredit.streamFinalOffset)
        (by simp [StreamCredit.readAddresses])).trans
          ((bank.streamField g (d := 328) (by decide)).trans view.finalSize),
      (eq (StreamCredit.address (creditArgs b).connection StreamCredit.connectionDoneOffset)
        (by simp [StreamCredit.readAddresses])).trans
          ((bank.connField g (d := 2144) (by decide)).trans view.consumed),
      (eq (StreamCredit.address (creditArgs b).connection StreamCredit.connectionMaxOffset)
        (by simp [StreamCredit.readAddresses])).trans
          ((bank.connField g (d := 2128) (by decide)).trans view.connMax),
      (eq (StreamCredit.address (creditArgs b).connection StreamCredit.connectionFlagsOffset)
        (by simp [StreamCredit.readAddresses])).trans
          ((bank.connField g (d := 72) (by decide)).trans view.connFlags)]
  · rw [StreamCredit.readWindows,cc,sc]

end Quic.StreamTell.Registered
