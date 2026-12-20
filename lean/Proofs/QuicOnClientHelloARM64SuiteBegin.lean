import Proofs.QuicOnClientHelloARM64SuiteReject

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

structure SuiteAt (a : Invocation os) (s : Arm64.State) (cur last : Address) (xs ys : Wire) (mask : Address) (off : Nat) : Prop where
  exit : ExitAt a s off
  outside : ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
    bytes s.mem v.toNat = bytes a.initial.mem v.toNat
  window : Window a.b (bytes s.mem) cur last xs ys
  conn : reg s 19 = a.b.connection
  limit : reg s 22 = a.b.stop
  work : reg s 28 = a.b.work
  tls : reg s 20 = a.b.tls
  base : reg s 27 = a.b.stateBase
  key : reg s 24 = 0
  group : reg s 26 = 0
  flags : reg s 23 = mask
  cursor : reg s 0 = cur
  bound : reg s 21 = last
  savedEnd : reg s 25 = last

def saveEndLog (b : Buffers) : List Event :=
  [⟨b.entry+308,4,[]⟩]

theorem saveEndScope (e : Loaded l a) : Scoped os.profile a.b (saveEndLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 308)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem saveSuiteEnd (e : Loaded l a) (c : Children Arm64.State)
    {body : Wire} {n : Nat} (h : SuiteLengthAt a s body 308)
    (value : reg s 21 = (a.b.start+2+32+1+2 + BitVec.ofNat 64 n))
    (fits : n ≤ body.length) :
    ∃ t, Route engine os.profile a.b c ((saveEndLog a.b).map Observation.step) s t ∧
      SuiteAt a t (a.b.start+2+32+1+2) (a.b.start+2+32+1+2 + BitVec.ofNat 64 n)
        (body.take n) (body.drop n) 0 312 := by
  have g := e.geometry
  have f := h.exit
  have path : Path engine os.profile a.b (saveEndLog a.b) s (inst308 s) :=
    at_inst308 e f.frame f.live f.pc
  have pc : (inst308 s).pc = a.b.entry + 312 := by
    change s.pc + 4 = _
    rw [f.pc,BitVec.add_assoc];rfl
  exact ⟨_,.block path (saveEndScope e),⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,
    h.outside,h.tail.takeWindow fits,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,
    h.next,value,value⟩

end Quic.OnClientHello.ARM64
