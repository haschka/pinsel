AC_PREREQ([2.69])
AC_INIT([pinsel], [1.0], [https://github.com/haschka/pinsel/issues],
        [pinsel], [https://github.com/haschka/pinsel])
AC_CONFIG_SRCDIR([pinsel.c])
AC_CONFIG_AUX_DIR([build-aux])
AM_INIT_AUTOMAKE([1.13 foreign -Wall dist-xz no-dist-gzip])
AM_SILENT_RULES([yes])

AC_PROG_CC
PKG_PROG_PKG_CONFIG

AC_SEARCH_LIBS([floor], [m])
AC_SEARCH_LIBS([pthread_create], [pthread])
dnl Imlib2 decodes the pictures, so pinsel opens whatever feh opens: png, jpeg,
dnl heif/heic, avif, webp, jxl, tiff, gif, bmp, svg, ... depending on the loaders
dnl Imlib2 was built with. 1.11 has imlib_load_image_mem.
PKG_CHECK_MODULES([DEPS], [imlib2 >= 1.11 x11 cairo cairo-xlib pangocairo libcurl json-c])

AC_CONFIG_FILES([Makefile])
AC_OUTPUT
