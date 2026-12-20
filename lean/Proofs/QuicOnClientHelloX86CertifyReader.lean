import Expected.QuicOnClientHelloX86Reader
import Proofs.QuicOnClientHelloReaderSlice
import Proofs.QuicOnClientHelloX86ReaderSites

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
open Quic.StreamFree.Registered (submem subinside)
variable {r : ReaderPlan os.profile} {lo : Address} {xs : Wire}

structure Calling (a : Invocation os) (r : ReaderPlan os.profile) (s : Cpu) (lo : Address) (xs : Wire) : Prop where
  frame : Framed a s
  outside : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem)
  bank : Saved os.profile a.b (bytes s.mem) (saved a.initial)
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  address : liveReader a r s = readerAt a r s lo (endOf lo xs)
  admitted : TPRead.X86_64.Admitted (a.calls (readerSite os.profile)) (readerAt a r s lo (endOf lo xs))
  payload : TPRead.Registered.incomingWire (r.buffers a.b lo (endOf lo xs)) (bytes s.mem) = xs

theorem certifyReader (e : Loaded l a) (z : ReaderImage a r)
    (f : Framed a s) (outside : Unpublished os.profile a.b (bytes a.initial.mem) (bytes s.mem))
    {tail : Wire} (span : Span a.b (bytes s.mem) lo (xs ++ tail))
    (pc : s.rip = a.b.child .params)
    (sp : s.regs.rsp = a.b.fp os.profile-8)
    (ret : s.mem.readSize .q (a.b.fp os.profile-8) = a.b.entry+2434)
    (arg : s.regs.rdi = lo) (limit : s.regs.rsi = endOf lo xs)
    (conn : s.regs.rbx = a.b.connection) (live : s.ms = none) (df : s.flags.df = false) :
    TPRead.X86_64.Admitted (a.calls (readerSite os.profile)) (readerAt a r s lo (endOf lo xs)) := by
  let hi := endOf lo xs
  have g := e.geometry
  have valid := (outside.record g).valid e.valid
  have img := z.resources s f lo hi
    span.readerInside.1 span.readerInside.2
  have stk := g.readerStack r lo hi
  have sub := span.readerInside.2
  have scratch := g.readerScratch r lo hi
  refine ⟨?_,img.decoder,img.comparison,img.token⟩
  have arch : os.profile.stack = 8 := by cases os <;> rfl
  have stack : s.regs.rsp = (r.buffers a.b lo hi).sp := by
    change _ = a.b.fp os.profile - BitVec.ofNat 64 os.profile.stack
    rw [arch];exact sp
  refine ⟨rfl,z.layout.link,z.layout.located e.located e.link e.incoming.1,
    z.layout.geometry g span,pc,live,stack,?_,arg,limit,conn,valid,df,img.incoming,img.text,
    z.executable,?_,?_,?_⟩
  · change s.mem.readSize .q (a.b.fp os.profile - BitVec.ofNat 64 os.profile.stack) =
      a.b.entry + BitVec.ofNat 64 (readerResume os.profile)
    rw [arch,show readerResume os.profile = 2434 by cases os <;> rfl]
    exact ret
  · exact (e.executable _ g.readerReturn).2
  · intro v hit
    apply e.readable
    rcases hit with h|h|h
    · exact .inl h
    · exact .inr (.inl (submem sub h))
    · exact .inr (.inr (.inl (submem stk h)))
  · intro v hit
    apply e.writable
    rcases hit with h|h
    · exact .inl h
    · exact .inr (.inl (submem scratch h))

end Quic.OnClientHello.X86_64
