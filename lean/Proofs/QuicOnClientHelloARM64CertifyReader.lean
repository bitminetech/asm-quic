import Expected.QuicOnClientHelloARM64Reader
import Proofs.QuicOnClientHelloReaderSlice
import Proofs.QuicOnClientHelloARM64ReaderSites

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
open Quic.StreamFree.Registered (submem subinside)
variable {r : ReaderPlan os.profile} {lo : Address} {xs : Wire}

structure Calling (a : Invocation os) (r : ReaderPlan os.profile) (s : Arm64.State) (lo : Address) (xs : Wire) : Prop where
  frame : Framed a s
  outside : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18
  address : liveReader a r s = readerAt a r s lo (endOf lo xs)
  admitted : TPRead.ARM64.Admitted (a.calls (readerSite os.profile)) (readerAt a r s lo (endOf lo xs))
  payload : TPRead.Registered.incomingWire (r.buffers a.b lo (endOf lo xs)) (bytes s.mem) = xs

theorem certifyReader (e : Loaded l a) (z : ReaderImage a r)
    (f : Framed a s) (outside : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem))
    {tail : Wire} (span : Span a.b (bytes s.mem) lo (xs ++ tail))
    (pc : s.pc = a.b.child .params)
    (sp : s.sp = a.b.fp os.profile)
    (ret : reg s 30 = a.b.entry+1952)
    (arg : reg s 0 = lo) (limit : reg s 1 = endOf lo xs)
    (conn : reg s 19 = a.b.connection) (live : s.status = .Running) :
    TPRead.ARM64.Admitted (a.calls (readerSite os.profile)) (readerAt a r s lo (endOf lo xs)) := by
  let hi := endOf lo xs
  have g := e.geometry
  have valid := (outside.record g).valid e.valid
  have img := z.resources s ⟨Quic.StreamAdvance.ARM64.MemoryFrame.outside f,Quic.StreamAdvance.ARM64.MemoryFrame.perm f⟩ lo hi
    span.readerInside.1 span.readerInside.2
  have stk := g.readerStack r lo hi
  have sub := span.readerInside.2
  have scratch := g.readerScratch r lo hi
  refine ⟨?_,img.decoder,img.comparison⟩
  have stack : s.sp = (r.buffers a.b lo hi).sp := by
    change _ = a.b.fp os.profile - BitVec.ofNat 64 os.profile.stack
    rw [show BitVec.ofNat 64 os.profile.stack = 0 by cases os <;> rfl,sp];simp
  refine ⟨rfl,z.layout.link,z.layout.located e.located e.link e.incoming.1,
    z.layout.geometry g span,pc,live,stack,?_,arg,limit,conn,valid,img.incoming,img.text,
    ?_,?_,?_⟩
  · change reg s 30 = a.b.entry + BitVec.ofNat 64 (readerResume os.profile)
    rw [show readerResume os.profile = 1952 by cases os <;> rfl]
    exact ret
  · intro v n hit
    exact (Quic.StreamAdvance.ARM64.MemoryFrame.executable f v n).trans (z.executable v n hit)
  · intro v n hit
    apply Framed.read e f
    rcases hit with h|h|h
    · exact .inl h
    · exact .inr (.inl (subinside sub h))
    · exact .inr (.inr (.inl (subinside stk h)))
  · intro v n hit
    apply Framed.write e f
    rcases hit with h|h
    · exact .inl h
    · exact .inr (.inl (subinside scratch h))

end Quic.OnClientHello.ARM64
