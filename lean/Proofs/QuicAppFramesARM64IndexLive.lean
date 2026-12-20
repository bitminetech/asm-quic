import Expected.QuicAppFramesARM64IndexCall
import Proofs.QuicAppFramesIndexLink
import Proofs.QuicAppFramesARM64FirstIndex
namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {x : Slot} {m : Bytes} {n : Nat}

def lookupSlots (a : Invocation os) (x : Slot) :=
  (indexOffset os.profile,BitVec.ofNat 64 x.index.toNat) :: dataSlots a

structure BeforeLookup (a : Invocation os) (m : Bytes) (n : Nat)
    (x : Slot) (s : Arm64.State) : Prop where
  active : Active a s (callOffset .lookup) n
  bank : Installed os.profile a.b m (bytes s.mem) (lookupSlots a x)
  table : reg s 0 = tablePtr a.b
  input : reg s 1 = indexInput os.profile a.b
  output : reg s 2 = indexOutput os.profile a.b

structure AtLookup (a : Invocation os) (m : Bytes) (x : Slot) (s : Arm64.State) : Prop where
  frame : Framed a s
  bank : Installed os.profile a.b m (bytes s.mem) (lookupSlots a x)
  pc : s.pc = a.b.child .index
  live : s.status = .Running
  sp : s.sp = childSP os.profile a.b
  table : reg s 0 = tablePtr a.b
  input : reg s 1 = indexInput os.profile a.b
  output : reg s 2 = indexOutput os.profile a.b
  arena : reg s 27 = a.b.arena
  link : reg s 30 = resume a.b Call.lookup

theorem enterLookup (e : Loaded l a) (h : BeforeLookup a m n x s) :
    let t := invoke a.b Call.lookup s
    Path engine os.profile a.b [callEvent a.b Call.lookup] s t ∧ AtLookup a m x t := by
  intro t
  have act := h.active
  have path := invokePath Call.lookup e act.frame act.pc act.live
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  have pc : t.pc = a.b.child .index := (rfl : a.b.child Call.lookup.kind = a.b.child .index)
  exact ⟨path,act.frame,h.bank,pc,act.live,act.sp.trans top.symm,h.table,h.input,h.output,act.arena,rfl⟩

theorem AtLookup.values (h : AtLookup a m x s) (e : Loaded l a)
    (table : wordAt m (tablePtr a.b) = BitVec.ofNat 64 a.b.table) :
    s.mem.read64 (tablePtr a.b) = BitVec.ofNat 64 a.b.table ∧
    s.mem.read64 (indexInput os.profile a.b) = BitVec.ofNat 64 x.index.toNat := by
  have g := e.geometry
  have tab : (tablePtr a.b).toNat+8 ≤ 2^64 := subvalid g.state (indexTable g)
  have inp : (indexInput os.profile a.b).toNat+8 ≤ 2^64 := subvalid g.scratch (indexIn g)
  rw [Quic.TPWrite.ARM64.read_word _ _ tab,Quic.TPWrite.ARM64.read_word _ _ inp]
  exact ⟨(sameWord g.state (indexTable g) (fun _ => h.bank.state g)).trans table,
    h.bank.value (indexOffset os.profile) _ List.mem_cons_self⟩

end Quic.AppFrames.ARM64
