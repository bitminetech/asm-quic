import Proofs.QuicOnStreamWriteResetCode

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem subinside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamDrop.Registered (rxWord stackWritable)

set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

variable {p : Profile} {b : Buffers}


namespace Geometry

variable (g : Geometry p b)
include g

theorem offsetBound : Within (b.resetBuffers p).offsetRegion (b.scratch p) := g.locator.1
theorem errorBound : Within (b.resetBuffers p).errorRegion (b.scratch p) := g.error.1


theorem dropGeo :
    StreamDrop.Registered.Geometry p (((b.resetBuffers p).drop p)) := by
  have rf := g.resetFrames
  have mem := g.dropCode
  have stack := rf.drop
  have arg := g.offsetBound
  have before := g.resetCode
  have ret := g.dropReturn
  refine ⟨⟨g.stateAlign, g.locator.2.2⟩, rf.dropRoom, g.state, arg.valid g.scratch,
    stack.valid g.scratch, g.executable mem, g.executable g.freeCode, g.arenaStack arg,
    ?_, ?_, ?_, g.dropFree, ?_⟩
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact g.arenaStack stack
    · exact g.arenaText mem
    · exact g.arenaText g.freeCode
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact g.offsetStack (by exact .tail _ (.head _))
    · exact g.stackText arg mem
    · exact g.stackText arg g.freeCode
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact g.stackText stack mem
    · exact g.stackText stack g.freeCode
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact apart_symm (g.arenaText before) _ ret
    · exact apart_symm (g.stackText stack before) _ ret
    · exact g.resetDrop _ ret
    · exact g.resetFree _ ret

theorem receiveGeo :
    StreamDropRx.Registered.Geometry p (((b.resetBuffers p).receiver p)) := by
  have rf := g.resetFrames
  have mem := g.recvCode
  have stack := rf.receive
  have arg := rf.word
  have before := g.dropCode
  have ret := g.recvReturn
  refine ⟨⟨g.stateAlign, rf.wordAligned⟩, rf.rxRoom, g.state, arg.valid g.scratch,
    stack.valid g.scratch, g.executable mem, g.executable g.freeCode, g.arenaStack arg,
    ?_, ?_, ?_, g.receiveFree, ?_⟩
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact g.arenaStack stack
    · exact g.arenaText mem
    · exact g.arenaText g.freeCode
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact rf.wordApart
    · exact g.stackText arg mem
    · exact g.stackText arg g.freeCode
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact g.stackText stack mem
    · exact g.stackText stack g.freeCode
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact apart_symm (g.arenaText before) _ ret
    · exact apart_symm (g.stackText stack before) _ ret
    · exact g.dropReceive _ ret
    · exact g.dropFree _ ret

theorem dropRoom : StreamDrop.Registered.Room p ((b.resetBuffers p).drop p) := by
  have rf := g.resetFrames
  exact ⟨g.receiveGeo, rf.recvApart, g.stackText rf.drop g.recvCode,
    apart_symm (g.stackText rf.receive g.dropCode), g.dropReceive,
    g.offsetStack (by exact .tail _ (.tail _ (.head _))),
    g.resetReceive _ g.dropReturn,
    apart_symm (g.stackText rf.receive g.resetCode) _ g.dropReturn, rf.childAligned⟩

end Geometry

end Quic.OnStreamWrite.Registered
