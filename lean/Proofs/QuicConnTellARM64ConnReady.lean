import Proofs.QuicConnTellARM64ConnNested
import Expected.QuicConnTellARM64ConnImage
import Proofs.QuicConnTellHandleData
import Proofs.QuicConnTellARM64RoomAdmit
import Proofs.QuicConnTellARM64Frame

namespace Quic.ConnTell.ARM64
variable {closing : Bool}
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.ConnHandle.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Arm64.State}


variable {a : Invocation os} {out : Address}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.ARM64 (bytes_address MemoryFrame)
open Quic.TPWrite.ARM64 (read_word)
open Quic.HeapFree.Registered (inside)

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

structure AtConn (closing : Bool) (a : Invocation os) (s : Arm64.State) (out : Address) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = a.b.child .connHandle
  base : ConnHandle.ARM64.statePtr s = a.b.arena
  slot : ConnHandle.ARM64.generationPtr s = a.b.connection
  output : ConnHandle.ARM64.outputPtr s = out
  sp : s.sp = childSP os.profile a.b
  link : s.readReg64 (.gpr 30) = continuation (a.calls (connSite os.profile closing))
  dst : inside a.b.list out 8
  aligned : out.toNat % 8 = 0

theorem connEntry (e : Loaded l a) : (a.calls (connSite os.profile closing)).actualEntry = a.b.child .connHandle := by
  have h := e.located.child (connSite os.profile closing)
  rw [connSiteKind] at h
  exact h.symm

theorem connLoadEntry (l : Load os.profile) : (connLoad l).actualEntry = l.actualEntry :=
  by cases os <;> rfl

theorem connTarget (l : Load os.profile) : continuation l = (connLoad l).actualCall + 4 :=
  by cases os <;> rfl

theorem AtConn.key (k : AtConn closing a s out) (e : Loaded l a) :
    (ConnHandle.ARM64.registered (connOS os)).publicKey (connLoad (a.calls (connSite os.profile closing))) s =
      connKey os.profile closing a.b a.calls out := by
  simp only [ConnHandle.ARM64.registered,connKey,ConnHandle.ARM64.tablePtr,k.base,k.slot,k.output,k.sp,connTarget,
    connLoadEntry,connEntry (closing := closing) e]

theorem AtConn.image (k : AtConn closing a s out) (z : ConnImage a) :
    ConnHandle.ARM64.HasImage (a.b.child .connHandle) s.mem := by
  apply z.image _ _ (MemoryFrame.perm k.frame)
  intro v hit
  have eq := k.frame.outside _ (z.protectedData _ hit)
  exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))

theorem AtConn.linked (k : AtConn closing a s out) (e : Loaded l a) :
    ConnHandle.Registered.LinkedCall (connOS os).profile (connLoad (a.calls (connSite os.profile closing)))
      s.mem.read8 (fun v n => s.mem.canExec v n = true) out := by
  have text := (k.frame.text e).linked
  have bind := e.located.connLinked closing e.link e.incoming.1 e.geometry text
    (exec := fun v n => s.mem.canExec v n = true)
    (fun v n hit => (MemoryFrame.executable k.frame _ _).trans (e.executable v n hit)) k.dst
  cases os <;> exact bind

theorem AtConn.input (k : AtConn closing a s out) (g : Geometry os.profile a.b) {q : Request}
    (data : HandleData a.b (bytes s.mem) q) :
    ConnHandle.ARM64.input s = ⟨word ConnAt.tableOffset,word a.b.layout.conn,generation (bytes s.mem) a.b.connection⟩ := by
  have gen := Quic.HeapAlloc.ARM64.le32 s.mem a.b.connection (subvalid g.state g.generationInside)
  change HeapAlloc.readLE (bytes s.mem) a.b.connection.toNat 4 = _ at gen
  have table : (a.b.arena+912).toNat + 8 ≤ 2^64 := subvalid g.state (g.metadata (d := 912) (by decide))
  rw [ConnHandle.ARM64.input,ConnHandle.ARM64.tablePtr,k.base,k.slot,read_word _ _ table,data.connTable,
    generation,gen,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have off : a.b.connection - a.b.arena = word a.b.layout.conn := by
    rw [Buffers.connection,BitVec.add_comm,BitVec.add_sub_cancel]
  rw [off]

theorem AtConn.apart (k : AtConn closing a s out) (e : Loaded l a) (z : ConnImage a) :
    ∀ i j, i < 52 → j < 8 →
      (connLoad (a.calls (connSite os.profile closing))).actualEntry + BitVec.ofNat 64 i ≠ ConnHandle.ARM64.outputPtr s + BitVec.ofNat 64 j := by
  intro i j hi hj
  rw [connLoadEntry,connEntry (closing := closing) e,k.output]
  intro eq
  apply (z.protectedData _ (offset_in z.valid (a := a.b.child .connHandle)
    (w := (connCode a.b).size) (by simp [HeapAlloc.Registered.inside,connCode]) hi)).2.1
  rw [eq]
  exact offset_in e.geometry.list k.dst hj

end Quic.ConnTell.ARM64
