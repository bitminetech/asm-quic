import Reference.QuicStreamFree

namespace Quic.ConnFree

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)

/-- Connection teardown in asm-quic 88a19746540dea0e80c9d04d447ef6aca6b8423a.
    The slot offsets below follow include/state.inc. Queue ownership and
    removal use the same rules as docs/reference/streams.md. -/
structure Layout where
  connections : Nat
  streams : Nat
  owner : Nat

structure Member where
  index : Nat
  tx : List Nat
  rx : List Nat

def Member.blocks (s : Member) := s.tx ++ s.rx

def Layout.focus (l : Layout) (i : Nat) (suffix : List Nat) : StreamFree.Layout :=
  ⟨l.connections, l.streams, l.owner, i, [], suffix⟩

def Layout.base (l : Layout) := l.focus 0 []
def Layout.conn (l : Layout) := l.base.conn
def Layout.space (l : Layout) (i : Nat) := l.conn + 344 + 496 * i
def Layout.ctx (l : Layout) (i : Nat) := l.space i + 368
def Layout.crx (l : Layout) (i : Nat) := l.space i + 392
def Layout.tls (l : Layout) := l.conn + 2032
def Layout.sent (l : Layout) := l.conn + 2192
def Layout.cap (l : Layout) := l.conn + 2200
def Layout.token (l : Layout) := l.conn + 328
def Layout.used (l : Layout) := l.conn + 4

structure Space where
  tx : Nat
  rx : Nat

/-- Capacity and history are absent from the public state if the ring
    has not yet been allocated. The live record count is immaterial. -/
structure Fields where
  tls : Nat
  ring : Nat
  capacity : Nat
  history : Nat
  token : Nat
  spaces : Nat → Space

def Fields.descriptor (f : Fields) := f.ring + 128 * f.capacity

structure Encoding {m : Bytes} {n : Nat} (l : Layout) (h : Heap m n) (f : Fields) : Prop where
  tls : readLE m l.tls 8 = f.tls
  ring : readLE m l.sent 8 = f.ring
  missing : f.ring = 0 → f.capacity = 0 ∧ f.history = 0
  trailer : f.ring ≠ 0 →
    readLE m l.cap 8 = f.capacity ∧ readLE m f.descriptor 8 = f.history ∧
    ∃ b, allocatedBlock h f.ring = some b ∧
      f.descriptor + 24 ≤ h.start + b.offset + blockBytes b.order
  token : readLE m l.token 8 = f.token
  spaces : ∀ i < 3, readLE m (l.ctx i) 8 = (f.spaces i).tx ∧
    readLE m (l.crx i) 8 = (f.spaces i).rx

inductive Effect where
  | release (off : Nat)
  | clear (field : Nat)

def Effect.blocks : Effect → List Nat
  | .release off => if off = 0 then [] else [off]
  | .clear _ => []

def Fields.sentBlocks (f : Fields) : List Effect :=
  if f.ring = 0 then [] else
    (if f.history = 0 then [] else [.release f.history]) ++ [.release f.ring]

def spaceEffects (l : Layout) (i : Nat) (s : Space) : List Effect :=
  [.release s.tx, .release s.rx, .clear (l.ctx i), .clear (l.crx i)]

def effects (l : Layout) (f : Fields) : List Effect :=
  [.release f.tls] ++ f.sentBlocks ++ [.release f.token] ++
    [0, 1, 2].flatMap (fun i => spaceEffects l i (f.spaces i))

def owned (l : Layout) (f : Fields) (ss : List Member) :=
  (effects l f).flatMap Effect.blocks ++ ss.flatMap Member.blocks

structure Directory {m : Bytes} {n : Nat} (l : Layout) (h : Heap m n) (ss : List Member) : Prop where
  bounds : StreamFree.Bounds l.base h.start
  header : StreamFree.Header l.base m
  unique : (ss.map Member.index).Nodup
  links : StreamFree.Links l.base m l.base.root (ss.map Member.index)
  queues : ∀ s ∈ ss, StreamDrop.Chain h (l.base.slot s.index) s.tx ∧
    StreamDropRx.Chain h (l.base.slot s.index) s.rx

structure Input {m : Bytes} {n : Nat} (l : Layout) (h : Heap m n) (f : Fields)
    (ss : List Member) : Prop where
  fields : Encoding l h f
  directory : Directory l h ss
  separate : (owned l f ss).Nodup
  live : ∀ off ∈ (effects l f).flatMap Effect.blocks, ∃ b, allocatedBlock h off = some b

def zero (field : Nat) : Write := ⟨field, 8, 0⟩

inductive Apply (n : Nat) : Bytes → List Effect → Bytes → Prop where
  | nil (m) : Apply n m [] m
  | release {m off rest u} (heap : Heap m n)
      (own : off = 0 ∨ ∃ b, allocatedBlock heap off = some b)
      (tail : Apply n (HeapFree.after heap off) rest u) :
      Apply n m (.release off :: rest) u
  | clear {m field rest u} (tail : Apply n ((zero field).apply m) rest u) :
      Apply n m (.clear field :: rest) u

inductive Retire (l : Layout) (n : Nat) : Bytes → List Member → Bytes → Prop where
  | nil (m) : Retire l n m [] m
  | cons {m mid out} {s : Member} {ss : List Member}
      (head : StreamFree.Result (l.focus s.index (ss.map Member.index)) n m s.tx s.rx mid)
      (tail : Retire l n mid ss out) :
      Retire l n m (s :: ss) out

def finish (l : Layout) (m : Bytes) : Bytes :=
  (Write.mk l.used 4 0).apply
    ((zero l.token).apply ((zero l.sent).apply ((zero l.tls).apply m)))

def Result (l : Layout) (n : Nat) (f : Fields) (ss : List Member) (m out : Bytes) : Prop :=
  ∃ mid last, Apply n m (effects l f) mid ∧ Retire l n mid ss last ∧ out = finish l last

def status : BitVec 64 := 0

end Quic.ConnFree
