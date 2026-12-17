import Expected.QuicShellBindNative
import Expected.QuicShellFcntlModel
import Expected.QuicWinsockModel

namespace Quic.ShellUDP.Bind
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.ShellBind (Replies)

def nestedSP (a : Profile) (p : Key) :=
  p.frame .bind a - BitVec.ofNat 64 a.stack

def caller (r : ShellFcntl.Request) : ShellFcntl.Caller :=
  if r.command = 4 then .nonblock else .cloexec

def descriptor (r : ShellFcntl.Request) : ShellFcntl.Resources :=
  ⟨r.fd,if r.command = 4 then none else some true,none⟩

def fcntlKey (a : ShellFcntl.Arch) (p : Key) (c : ShellFcntl.Caller) : ShellFcntl.Key :=
  let m := ShellFcntl.image a
  let ptr := addr a.profile p
  ⟨c,m.entry+p.slide,m.thunk+p.slide,m.iat+p.slide,p.api 5,
    plus ((m.site c).caller+p.slide) a.profile.callLength,nestedSP a.profile p,
    ptr,ptr+24,p.reserve - (ShellFcntl.frameSize a + a.profile.stack)⟩

def winsockKey (a : Winsock.Arch) (k : Winsock.Service) (p : Key) : Winsock.Key :=
  let m := Winsock.image a k
  let ptr := addr a.profile p
  ⟨m.entry+p.slide,m.thunk+p.slide,m.iat+p.slide,p.api (if k = .startup then 7 else 8),
    plus (m.caller+p.slide) a.profile.callLength,nestedSP a.profile p,
    ptr,ptr+8,p.reserve - (Winsock.frameSize a k + a.profile.stack)⟩

def winResources (k : Winsock.Service) (fd : Word) : Winsock.Resources :=
  match k with
  | .startup => ⟨0,none,none⟩
  | .reset => ⟨1,some fd,none⟩

def winQuery (k : Winsock.Service) (fd : Word) : Query :=
  match k with
  | .startup => .provider (.startup (Winsock.request k fd))
  | .reset => .provider (.reset (Winsock.request k fd))

def winChild (k : Winsock.Service) : Child :=
  match k with
  | .startup => .startup
  | .reset => .reset

def FcntlEntry {a : ShellFcntl.Arch} (m : ShellFcntl.Model a)
    (p : Key) (s : m.CPU) (r : ShellFcntl.Request) :=
  let key := fcntlKey a p (caller r)
  m.descriptor key s = r ∧ ∃ l, Binding l p (.provider (.fcntl r)) .fcntl ∧
    m.Entry l key s (descriptor r)

/-- In this profile the import remains resolved across both calls.
    Stability is imposed only at the libSystem boundary. -/
def FcntlRun {a : ShellFcntl.Arch} (m : ShellFcntl.Model a)
    (p : Key) (e : Replies) (s : m.CPU) (r : ShellFcntl.Request) (t : m.CPU) :=
  let key := fcntlKey a p (caller r)
  let code := if r.command = 4 then e.nonblock else e.cloexec
  ∃ u v xs ys, ShellFcntl.Segment (m.engine key) key s xs u ∧ (m.engine key).pc u = key.api ∧
    ShellFcntl.Allowed code ∧ m.reply key u code v ∧
    (∀ x, key.slotRegion.Contains x → m.read v x = m.read u x) ∧
    ShellFcntl.Segment (m.engine key) key v ys t ∧ (m.engine key).pc t = key.ret

def WinEntry {a : Winsock.Arch} {k : Winsock.Service} (m : Winsock.Model a k)
    (p : Key) (s : m.CPU) (fd : Word) :=
  let key := winsockKey a k p
  m.descriptor key s = fd ∧ ∃ l, Binding l p (winQuery k fd) (winChild k) ∧
    m.Entry l key s (winResources k fd)

def WinRun {a : Winsock.Arch} {k : Winsock.Service} (m : Winsock.Model a k)
    (p : Key) (e : Replies) (s : m.CPU) (fd : Word) (t : m.CPU) :=
  ∃ h w, m.Run (winsockKey a k p) s (winResources k fd) h t w ∧
    h.code = (if k = .startup then e.startup else e.reset)

/-- Static loader obligations for the library helper, import stub and
    its resolver cell. The callee register and argument conditions are
    established separately at each dynamic call. -/
structure FcntlImage (a : ShellFcntl.Arch) (p : Key) (c : ShellFcntl.Caller)
    (read : Address → BitVec 8) : Prop where
  space : ShellFcntl.frameSize a + a.profile.stack ≤ p.reserve
  geometry : ShellFcntl.Geometry a (fcntlKey a p c)
  link : ∃ l : Load a.profile, l.slide = p.slide ∧ ShellFcntl.Linked (a := a) l (fcntlKey a p c) read
  stack : ∀ x, ((fcntlKey a p c).stack a).Contains x →
    (p.stack .bind a.profile).Contains x ∧ x.toNat < (p.frame .bind a.profile).toNat

structure WinImage (a : Winsock.Arch) (p : Key) (k : Winsock.Service)
    (read : Address → BitVec 8) : Prop where
  space : Winsock.frameSize a k + a.profile.stack ≤ p.reserve
  geometry : Winsock.Geometry a k (winsockKey a k p)
  link : ∃ l : Load a.profile, l.slide = p.slide ∧ Winsock.Linked (a := a) k l (winsockKey a k p) read
  stack : ∀ x, ((winsockKey a k p).stack a k).Contains x →
    (p.stack .bind a.profile).Contains x ∧ x.toNat < (p.frame .bind a.profile).toNat

end Quic.ShellUDP.Bind
