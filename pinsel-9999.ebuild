EAPI=8

inherit autotools git-r3

DESCRIPTION="Paint with an image model behind a WebUI-style API, in an X11 window"
HOMEPAGE="https://github.com/haschka/pinsel"
EGIT_REPO_URI="https://github.com/haschka/pinsel.git"

LICENSE="MIT"
SLOT="0"
KEYWORDS=""

DEPEND="
	>=media-libs/imlib2-1.11
	net-misc/curl
	dev-libs/json-c:=
	x11-libs/libX11
	x11-libs/cairo[X]
	x11-libs/pango
	dev-libs/glib:2
"
RDEPEND="${DEPEND}"
BDEPEND="virtual/pkgconfig"

src_prepare() {
	default
	eautoreconf
}
